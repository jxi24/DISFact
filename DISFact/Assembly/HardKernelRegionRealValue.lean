import DISFact.Assembly.HardKernelRegionRealLine
import DISFact.Assembly.HardKernelRegionRealRoute

/-!
# [P4.h13.reg.c10] From the real-emission form to the value, for any graph

Transport of the form [P4.h13.reg.b.d13] to a labelling, the density of the target, the bare value from the limit of the
hard factor (`termEvalDBare_real`), and the class sum.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim

/-! ### Transport to a labelling -/

section Relabel

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[P4.h13.reg.c7.h4]** A list with the entries of a pair. -/
theorem eq_pair_of_perm {α : Type*} {l : List α} {a b : α} (h : l.Perm [a, b]) : l = [a, b] ∨ l = [b, a] := by
  match l, h with
  | [], h => simpa using h.length_eq
  | [_], h => simpa using h.length_eq
  | [u, v], h =>
    have hu : u = a ∨ u = b := by simpa using h.mem_iff.1 (List.mem_cons_self (a := u) (l := [v]))
    rcases hu with rfl | rfl
    · have := List.perm_singleton.1 ((List.perm_cons u).1 h)
      exact .inl (by rw [this])
    · have := List.perm_singleton.1 ((List.perm_cons u).1 (h.trans (List.Perm.swap _ _ _)))
      exact .inr (by rw [this])
  | _ :: _ :: _ :: _, h => simpa using h.length_eq

/-- **[P4.h13.reg.c7.h4a]** A list without repetition whose members are `a ≠ b`. -/
theorem eq_pair_of_mem {α : Type*} {l : List α} {a b : α} (hl : l.Nodup) (hne : a ≠ b)
    (h : ∀ e, e ∈ l ↔ e = a ∨ e = b) : l = [a, b] ∨ l = [b, a] :=
  eq_pair_of_perm ((List.perm_ext_iff_of_nodup hl (by simpa using hne)).2 fun e => (h e).trans (by simp))

/-- **[P4.h13.reg.c7.b1]** The two-cut data of a term of a labelling, from those of its pull-back. -/
theorem TwoCutReal.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ}
    (h : TwoCutReal t.unrelabel k j hq hg a s) (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = s) :
    TwoCutReal (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s := by
  have hreps : ∀ e, e ∈ cutReps (Γ := Γ.relabel σV σH) ↔ e = σH hq ∨ e = σH hg := by
    intro e
    refine (cutReps_relabel_perm (Γ := Γ) (σV := σV) (σH := σH)).mem_iff.trans ?_
    refine List.mem_map.trans ?_
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ((h.reps u).1 hu).imp (congrArg σH) (congrArg σH)
    · rintro (rfl | rfl)
      · exact ⟨hq, (h.reps _).2 (.inl rfl), rfl⟩
      · exact ⟨hg, (h.reps _).2 (.inr rfl), rfl⟩
  have hnd : (cutReps (Γ := Γ.relabel σV σH)).Nodup := (List.nodup_finRange _).filter _
  have hne : σH hq ≠ σH hg := fun e => h.nqg (σH.injective e)
  have hco : ∀ i, σH (t.unrelabel.route.coord i) = t.route.coord i := fun i => σH.apply_symm_apply _
  have hpair : ∀ e, (Γ.relabel σV σH).g.pair (σH e) = σH (Γ.g.pair e) :=
    fun e => relabel_pair (Γ := Γ) (σV := σV) (σH := σH) e
  have hl : ∀ e, t.route.loopCoeff (σH e) = t.unrelabel.route.loopCoeff e := fun _ => rfl
  obtain ⟨s1, s2, s3⟩ := solveLoops_two_cut (Γ := Γ.relabel σV σH) t (k := k) (j := j) h.ne h.all (eq_pair_of_mem hnd hne hreps)
    h.gk (by rw [hl, h.gj]; exact h.hs) (by rw [hl, h.qk]; exact h.ha)
    (fun i => (eikCoord_unrelabel t.route i).trans (he i))
    (hcg.imp (fun e => (hco j).symm.trans (congrArg σH e))
      fun e => (hco j).symm.trans ((congrArg σH e).trans (hpair _).symm))
    (fun i => ⟨fun e => (hcq i).1 (σH.injective ((hco i).trans e)),
      fun e => (hcq i).2 (σH.injective ((hco i).trans (e.trans (hpair _))))⟩)
  exact
    { ne := h.ne, all := h.all, nqg := hne, reps := hreps, solve := s2, len := s1, det := s3, ha := h.ha, hs := h.hs
      qk := h.qk, gk := h.gk, gj := h.gj, hard := h.hard, pq := h.pq, pg := h.pg, lg := hlg, lq := h.lq
      mom := h.mom }

/-- **[P4.h13.reg.c7.b2]** The real-emission form of a term of a labelling, from that of its pull-back and the transport
of the pre-integrand. -/
theorem RealForm.of_unrelabel {t : Term (Γ.relabel σV σH)} {k j : Fin Γ.g.loops} {hq hg : Fin Γ.g.nH} {a s : ℤ}
    {P x qm : ℝ} {h : ℂ → ℝ → ℝ → ℝ → ℂ} {dens : LC → ℂ} (F : RealForm t.unrelabel k j hq hg a s P x qm h dens)
    (he : ∀ i, eikCoord t.unrelabel.route i = false)
    (hcg : t.unrelabel.route.coord j = hg ∨ t.unrelabel.route.coord j = Γ.g.pair hg)
    (hcq : ∀ i, t.unrelabel.route.coord i ≠ hq ∧ t.unrelabel.route.coord i ≠ Γ.g.pair hq)
    (hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = s) (hct : t.pdfCt = none)
    (hpre : ∀ (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ), preIntegrandD t ⟨Pi.single j 1, L, lsq, true⟩ η d =
      preIntegrandD t.unrelabel ⟨Pi.single j 1, L, lsq, true⟩ η d) :
    RealForm (Γ := Γ.relabel σV σH) t k j (σH hq) (σH hg) a s P x qm h dens where
  two := RegionReal.TwoCutReal.of_unrelabel F.two he hcg hcq hlg
  loops := F.loops
  pdf := F.pdf
  pct := hct
  ons := (onShellInsertion_unrelabel_term t).trans F.ons
  shape := (hardShape_unrelabel t.route).trans F.shape
  q := F.q
  pre := fun ℓ ρ η ε h1 h2 h3 h4 => (hpre _ _ _ _).trans (F.pre ℓ ρ η ε h1 h2 h3 h4)

end Relabel

/-! ### The density -/

section Density

variable {nf : ℕ}

/-- **[P4.h13.reg.c7.h5]** The quark density has the [H3] bounds. -/
theorem exists_holderDensity_quark {T : TargetSubgraph nf} (hT : T.CollinearScaling) (f : Fin nf) :
    ∃ α : ℝ, 0 < α ∧ HolderDensity T α (T.treeQuarkDensity f) := by
  obtain ⟨α, hα, -, hamp⟩ := exists_holderDensity_amp hT
  exact ⟨α, hα, HolderDensity.sum _ fun c _ => HolderDensity.sum _ fun i _ => HolderDensity.sum _ fun j _ =>
    (hamp _ _ _ _).const_mul _⟩

/-- **[P4.h13.reg.c7.h6]** The support of the quark density, from [H3]. -/
theorem treeQuarkDensity_support {T : TargetSubgraph nf} (hT : T.CollinearScaling) (f : Fin nf) (k : LC)
    (hk : k.plus ≤ 0 ∨ T.Pplus < k.plus) : T.treeQuarkDensity f k = 0 := by
  have hP := T.Pplus_pos
  unfold TargetSubgraph.treeQuarkDensity
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  refine mul_eq_zero_of_right _ ?_
  by_contra hne
  have h := hT.support _ _ _ _ hne
  have e : (∑ j : Fin ([(.quark f, true), (.antiquark f, false)] : List (FieldKind nf × Bool)).length with
      (([(.quark f, true), (.antiquark f, false)] : List (FieldKind nf × Bool)).get j).2 = true,
        ((![k, k] : Fin 2 → LC) j).plus) = k.plus := by
    rw [Finset.sum_filter]
    exact (Fin.sum_univ_two _).trans (by simp)
  have h1 := h.1
  have h2 := h.2
  erw [e] at h1 h2
  rw [div_le_one hP] at h2
  have h3 : 0 < k.plus := by
    by_contra h4
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 h4) hP.le))
  rcases hk with hk | hk <;> linarith

end Density

/-! ### The value -/

section Value

variable {th : QCDTheory}

/-- **[P4.h13.reg.c10.h1]** `1 − ε ≠ 0`. -/
theorem one_sub_ne_zero_of_norm {ε : ℂ} (h1 : ‖ε‖ < 1) : (1 - ε : ℂ) ≠ 0 := by
  intro h
  have := SE.re_lt_one_of_norm_lt_one h1
  have h' := congrArg Complex.re h
  simp at h'; linarith

/-- **[P4.h13.reg.c7.h7]** The photon weights of `F₂` in the region frame `P = (P⁺, 0, 0)`. -/
theorem photonSplit_region {P x qm Q : ℝ} (hP : 0 < P) (hx : 0 < x) (hqm : 0 < qm) (hQ : 2 * qm * (x * P) = Q ^ 2)
    {ε : ℂ} (h1 : ‖ε‖ < 1) :
    photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ Q .F2 =
      (2 * x / (2 - 2 * ε), 2 * (3 - 2 * ε) * (2 * x ^ 2) / (P * qm * (2 - 2 * ε))) := by
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h2 : (4 - 2 * ε - 2 : ℂ) = 2 * (1 - ε) := by ring
  have h3 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
  have h4 : (4 - 2 * ε - 1 : ℂ) = 3 - 2 * ε := by ring
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hqC : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm.ne'
  have hQC : (Q : ℂ) ^ 2 = 2 * qm * (x * P) := by exact_mod_cast hQ.symm
  have e1 : LC.dot ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ = P * qm := by simp [LC.dot]
  have e2 : LC.dot ⟨P, 0, 0⟩ ⟨P, 0, 0⟩ = 0 := by simp [LC.dot]
  simp only [photonSplit, e1, e2, h2, h3, h4, hQC]
  push_cast
  refine Prod.ext ?_ ?_ <;> field_simp <;> ring

/-- **[P4.h13.reg.c7.h8]** `yInt` is linear in the coefficients. -/
theorem yInt_mul (Q2 z : ℝ) (ε c c0 c1 c2 : ℂ) :
    yInt Q2 z ε (c * c0) (c * c1) (c * c2) = c * yInt Q2 z ε c0 c1 c2 := by unfold yInt; ring

/-- **[P4.h13.reg.c10.a] The bare value [GE.E30] of a term of real-emission form**, for any kernel `Ker` whose plus part
is the `y` integral of the limit of the hard factor times `P⁺`: `x` times the convolution with the bare tree PDF. -/
theorem termEvalDBare_real {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    {Γ : CutGraph th.nf} {t : Term Γ} (hk : t.kin = disKin th ct T .F2 x Q μ) (hct : ∀ ε, ctCoeff t ε = 1)
    (hg : ∀ ε, FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) = FR.couplingFactor μ ε 2) {k j : Fin Γ.g.loops} {hq hg' : Fin Γ.g.nH} {a s : ℤ}
    {h : ℂ → ℝ → ℝ → ℝ → ℂ} {h0 : ℂ → ℝ → ℝ → ℂ} {c0 c1 c2 d0 d1 d2 : ℂ → ℝ → ℂ}
    (F : RealForm t k j hq hg' a s T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) h (T.treeQuarkDensity f))
    (Hh : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), RealHard (h ε) (h0 ε) T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) ∧
      ∀ z ∈ Ioo x 1, ∀ u ∈ Ioo (0 : ℝ) 1, h0 ε (x / z) u = c0 ε z / u + c1 ε z + c2 ε z * u)
    {Ker : ℂ → CoeffFn} (hfam : PolyFamily Ker 1)
    (hplus : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < 1 → ∀ z ∈ Ioo x 1, (Ker ε).plus z =
      realNorm (th.charge f) μ ε * yInt (Q ^ 2) z ε (d0 ε z) (d1 ε z) (d2 ε z) / z)
    (hcd : ∀ ε : ℂ, ε ≠ 0 → ‖ε‖ < 1 → ∀ z ∈ Ioo x 1, T.Pplus * c0 ε z = realPre (th.charge f) * d0 ε z ∧
      T.Pplus * c1 ε z = realPre (th.charge f) * d1 ε z ∧ T.Pplus * c2 ε z = realPre (th.charge f) * d2 ε z) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (Ker ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hP := T.Pplus_pos
  set qm := Q ^ 2 / (2 * x * T.Pplus) with hqmd
  have hqm : 0 < qm := by positivity
  have hQ2 : 2 * qm * (x * T.Pplus) = Q ^ 2 := by rw [hqmd]; field_simp
  obtain ⟨α, hα, hα1, Hf⟩ := exists_treePdf_holderAt' T hT
  obtain ⟨⟨F0, L0, hH⟩, -⟩ := Hf f x ⟨hx, hx1⟩
  have hfam' : PolyFamily Ker α := ⟨fun ε h0 h1 => hfam.poly ε h0 (h1.trans_le hα1),
    fun ε h0 h1 => hfam.delta ε h0 (h1.trans_le hα1), fun ε h0 h1 => hfam.reg ε h0 (h1.trans_le hα1),
    fun z hz ε h0 h1 => hfam.holo z hz ε h0 (h1.trans_le hα1), hfam.mero⟩
  obtain ⟨hmer, -⟩ := hH.conv_analytic hfam' hα le_rfl
  set f0 := collinsTreePdf T (T.treeQuarkDensity f) with hf0
  obtain ⟨β, hβ, hdens⟩ := exists_holderDensity_quark hT f
  have HD := realDens_of_holder hβ hdens (treeQuarkDensity_support hT f) hx
  have hμC : (μ : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hcoup : ∀ ε : ℂ, FR.couplingFactor μ ε 2 ≠ 0 := fun ε => by
    unfold FR.couplingFactor; rw [Complex.cpow_def_of_ne_zero hμC]; exact Complex.exp_ne_zero _
  have hcm : MeromorphicAt (fun ε : ℂ => (FR.couplingFactor μ ε 2)⁻¹) 0 := by
    unfold FR.couplingFactor
    have : Differentiable ℂ fun ε : ℂ => (μ : ℂ) ^ (((2 : ℕ) : ℂ) * ε) := fun ε =>
      ((differentiableAt_id.const_mul _).const_cpow (.inl hμC))
    exact (this.analyticAt 0).meromorphicAt.inv
  have hball : ∀ᶠ ε in 𝓝[{z : ℂ | z.re < 0}] (0 : ℂ), ‖ε‖ < α ∧ ε.re < 0 := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) hα), self_mem_nhdsWithin] with ε h1 h2
    exact ⟨mem_ball_zero_iff.1 h1, h2⟩
  have hv := F.termEvalDBare_eq hP hqm hx hx1
    Hh
    HD (K := fun ε => (FR.couplingFactor μ ε 2)⁻¹ * (x * conv (Ker ε) f0 x))
    (hcm.fun_mul ((MeromorphicAt.const _ 0).fun_mul hmer)) (by
      filter_upwards [hball] with ε hε
      have hε0 : ε ≠ 0 := by rintro rfl; simpa using hε.2
      have hε1 : ‖ε‖ < 1 := hε.1.trans_le hα1
      rw [(hH.conv_eq_integral hε.1 hε.2 (hfam'.poly ε hε0 hε.1) (hfam'.delta ε hε0 hε.1) (hfam'.reg ε hε0 hε.1)).2,
        intervalIntegral.integral_of_le hx1.le, integral_Ioc_eq_integral_Ioo, ← integral_const_mul,
        ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
      have hz0 := hx.trans hz.1
      have hxz : x / z < 1 := (div_lt_one hz0).2 hz.1
      have hpdf : ∫ p : LF.Momentum, T.treeQuarkDensity f ⟨x / z * T.Pplus, p.1, p.2⟩ =
          (2 * Real.pi : ℂ) ^ 4 * f0 (x / z) := by
        have h := collinsTreePdf_eq_integral (disKin th ct T .F2 x Q μ) hT true f (div_pos hx hz0) hxz
        have h2 : ((2 * Real.pi : ℂ) ^ 4)⁻¹ * ∫ p : LF.Momentum, T.treeQuarkDensity f ⟨x / z * T.Pplus, p.1, p.2⟩ =
          f0 (x / z) := h
        rw [← h2, mul_inv_cancel_left₀ (pow_ne_zero _ (by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)))]
      rw [hpdf, hplus ε hε0 hε1 z hz, hQ2]
      have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
      have hCc : ∀ c0 c1 c2 d0 d1 d2 w v : ℂ, w * c0 = v * d0 → w * c1 = v * d1 → w * c2 = v * d2 →
          w * yInt (Q ^ 2) z ε c0 c1 c2 = v * yInt (Q ^ 2) z ε d0 d1 d2 := fun c0 c1 c2 d0 d1 d2 w v e0 e1 e2 => by
        rw [← yInt_mul, ← yInt_mul, e0, e1, e2]
      have hpow : loopNorm ε * (2 * Real.pi : ℂ) ^ 4 = hardMeasure ε := by
        have h2 : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : 2 * Real.pi ≠ 0)
        unfold loopNorm hardMeasure
        rw [Complex.cpow_sub _ _ h2, show (4 : ℂ) = ((4 : ℕ) : ℂ) by norm_num, Complex.cpow_natCast]
        have h3 : (2 * Real.pi : ℂ) ^ (2 * ε) ≠ 0 := by
          rw [Complex.cpow_def_of_ne_zero h2]; exact Complex.exp_ne_zero _
        field_simp
      obtain ⟨m0, m1, m2⟩ := hcd ε hε0 hε1 z hz
      have hmain := hCc (w := T.Pplus * loopNorm ε) (v := loopNorm ε * realPre (th.charge f))
        (d0 := d0 ε z) (d1 := d1 ε z) (d2 := d2 ε z) (c0 := c0 ε z) (c1 := c1 ε z) (c2 := c2 ε z)
        (by linear_combination loopNorm ε * m0) (by linear_combination loopNorm ε * m1)
        (by linear_combination loopNorm ε * m2)
      rw [yInt_mul]
      unfold realNorm
      rw [← hpow]
      have alg : ∀ Y1 Y2 F r c L : ℂ, c ≠ 0 → T.Pplus * L * Y1 = L * r * Y2 →
          2 * (Real.pi : ℂ) ^ 2 * T.Pplus * ((x / z ^ 2) * (L * Y1 * ((2 * Real.pi) ^ 4 * F))) =
            c⁻¹ * (x * (c * (L * (2 * Real.pi) ^ 4) * (2 * (Real.pi : ℂ) ^ 2) * r * Y2 / z * (F / z))) := by
        intro Y1 Y2 F r c L hc h
        rw [show c⁻¹ * (x * (c * (L * (2 * Real.pi) ^ 4) * (2 * (Real.pi : ℂ) ^ 2) * r * Y2 / z * (F / z))) =
          (c⁻¹ * c) * (x * ((2 * Real.pi) ^ 4 * (2 * (Real.pi : ℂ) ^ 2) * (L * r * Y2) / z * (F / z))) by ring,
          inv_mul_cancel₀ hc, ← h]
        ring
      have hfin := alg _ _ (f0 (x / z)) _ _ _ (hcoup ε) hmain
      push_cast at hfin ⊢
      linear_combination -hfin)
  filter_upwards [hv] with ε hε
  have hpdf0 : ren.pdfBare T 0 (.quark f) μr ε = f0 := funext fun ξ => (pdfBare_zero_eq_collins ren T f μr ξ ε).1
  rw [hε, hct, hk, show (disKin th ct T .F2 x Q μ).μ = μ from rfl, hg, hpdf0, one_mul]
  exact mul_inv_cancel_left₀ (hcoup ε) _

/-! ### One labelling and the class sum -/

/-- **[P4.h13.reg.c10.b] The region term `T_{T} Γ` on a labelling** of `realG` is the bare value of one term of
real-emission form, from the form for the representative. -/
theorem exists_form_relabel {f : Fin th.nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool}
    (hD : (realG f p hp sx sy).IsDIS) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {x Q μ : ℝ} {hq hg : Fin 12}
    (hs0 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 0)) = true)
    (hs1 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p 1)) = false)
    (h0 : p 0 ≠ 0 ∧ p 0 ≠ 1) (h1 : p 1 ≠ 0 ∧ p 1 ≠ 1) (h8 : p 8 = 11)
    (hge : (hg ≠ 0 ∧ hg ≠ 1) ∧ p hg ≠ 0 ∧ p hg ≠ 1) {hs : List (Fin 12)}
    (hG : OneGluonChain (realG f p hp sx sy) (0 : Fin 5) (8 : Fin 12) hs)
    (hon : pairOnTargets (Γ := realG f p hp sx sy) hs [.quark (0 : Fin 12) (1 : Fin 12)] = true)
    (σV : Equiv.Perm (Fin (realG f p hp sx sy).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp sx sy).g.nH))
    (hroute : ∀ {R' : MomentumRouting ((realG f p hp sx sy).relabel σV σH)},
      routing ((realG f p hp sx sy).relabel σV σH) = some R' → ∃ k j, LoopRoute R'.unrelabel hq hg k j)
    {h : ℂ → ℝ → ℝ → ℝ → ℂ}
    (form : ∀ {R : MomentumRouting (realG f p hp sx sy)} {k j : Fin (realG f p hp sx sy).g.loops},
      LoopRoute R hq hg k j → ∀ l : List (UVSub (realG f p hp sx sy)),
        RealForm (realT0 (disKin th ct T .F2 x Q μ) R l) k j hq hg (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff hg j)
          T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) h (T.treeQuarkDensity f)) :
    ∃ (t : Term ((realG f p hp sx sy).relabel σV σH)) (k j : Fin (realG f p hp sx sy).g.loops) (a s : ℤ),
      targetTermD ct T .F2 x Q μ ((realG f p hp sx sy).relabel σV σH) = termEvalDBare radialDimReg t ∧
      t.kin = disKin th ct T .F2 x Q μ ∧ (∀ ε, ctCoeff t ε = 1) ∧
      (∀ ε, FR.couplingFactor μ ε (((realG f p hp sx sy).relabel σV σH).g.gPower -
        2 * ctOrderSum (Γ := (realG f p hp sx sy).relabel σV σH)) = FR.couplingFactor μ ε 2) ∧
      RealForm (Γ := (realG f p hp sx sy).relabel σV σH) t k j (σH hq) (σH hg) a s T.Pplus x
        (Q ^ 2 / (2 * x * T.Pplus)) h (T.treeQuarkDensity f) := by
  have hsum : ∑ v, qSource (realG f p hp sx sy) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (realG f p hp sx sy)) rfl
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, hL⟩ := hroute hR'
  have hatt : ∀ (b : Bool) (e : Fin 12), e ∈ quarkAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) b ↔
      e = (if b then 0 else 1) := by
    have V0 : ∀ e : Fin 12, (realG f p hp sx sy).g.vtx e ∈ ({(0 : Fin 5)} : Finset (Fin 5)) ↔ e = 0 ∨ e = 1 :=
      fun e => vtx_zero e
    have hk : ∀ e : Fin 12, e = 0 ∨ e = 1 → CutGraph.isQuarkLike ((realG f p hp sx sy).g.field e) := by
      rintro e (rfl | rfl) <;> trivial
    have hv : ∀ e : Fin 12, e = 0 ∨ e = 1 → (realG f p hp sx sy).g.vtx (p e) ∉ ({(0 : Fin 5)} : Finset (Fin 5)) := by
      rintro e (rfl | rfl) hh
      · exact ((V0 _).1 hh).elim h0.1 h0.2
      · exact ((V0 _).1 hh).elim h1.1 h1.2
    intro b e
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨a1, -, a3⟩, -⟩
      have a3 : (realG f p hp sx sy).side ((realG f p hp sx sy).g.vtx (p e)) = b := a3
      rcases (V0 e).1 a1 with rfl | rfl
      · rw [hs0] at a3; subst a3; rfl
      · rw [hs1] at a3; subst a3; rfl
    · rintro rfl
      cases b
      · exact ⟨⟨(V0 _).2 (.inr rfl), hv 1 (.inr rfl), hs1⟩, hk 1 (.inr rfl)⟩
      · exact ⟨⟨(V0 _).2 (.inl rfl), hv 0 (.inl rfl), hs0⟩, hk 0 (.inl rfl)⟩
  have t1 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) true = {(0 : Fin 12)} :=
    Finset.ext fun e => (hatt true e).trans Finset.mem_singleton.symm
  have t2 : quarkAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) false = {(1 : Fin 12)} :=
    Finset.ext fun e => (hatt false e).trans Finset.mem_singleton.symm
  obtain ⟨t, l, e1, e2, e3, e4⟩ := evalD_approx_relabel (Γ := realG f p hp sx sy) radialDimReg (σV := σV) (σH := σH)
    ({(0 : Fin 5)} : Finset (Fin 5)) t1 t2 ct T .F2 x Q μ hR'
  have F := form hL l
  let S : Fin 12 → Fin 12 → Prop := fun a b =>
    (pairOnTargets (Γ := realG f p hp sx sy) hs [.quark a b] ||
      (pairCuts (Γ := realG f p hp sx sy) hs [.quark a b]).isSome) = true
  have hr8 : (8 : Fin 12) ∉ hardAttach (realG f p hp sx sy) ({(0 : Fin 5)} : Finset (Fin 5)) := by
    simp [hardAttach, h8]
  have hc : PairClass (Γ := realG f p hp sx sy) S (0 : Fin 5) (8 : Fin 12) t.unrelabel := by
    rw [e3]
    exact (PairClass.base (Γ := realG f p hp sx sy) S (0 : Fin 5) (8 : Fin 12) _ R'.unrelabel l).approx
      (Finset.mem_singleton_self _) hr8 (Bool.or_eq_true_iff.2 (.inl hon))
  have hr : t.unrelabel.route = R'.unrelabel := by rw [e3]; rfl
  have hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH hg) = (R'.unrelabel.loopCoeff hg j : ℂ) := by
    intro i
    have e : ({ t.unrelabel with kin := (cutTerm t i).kin } : Term (realG f p hp sx sy)) =
        realT0 (cutTerm t i).kin R'.unrelabel l := by rw [e3]; rfl
    exact (congrArg (fun u : Term (realG f p hp sx sy) => ltCoeff u (Pi.single j 1) hg) e).trans
      (hL.lt h0 (cutTerm t i).kin l hge)
  have h3' : realT0 (disKin th ct T .F2 x Q μ) R'.unrelabel l = t.unrelabel := e3.symm
  rw [h3'] at F
  have G := F.of_unrelabel (by rw [hr]; exact HardKernelReal.eikCoord_false _ LoopRoute.field_ne)
    (by rw [hr]; exact hL.cg) (by rw [hr]; exact hL.cq) hlg e1 fun L lsq η d =>
      hc.preIntegrandD hG (fun _ _ h => h) (by rw [e2]; rfl) ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  refine ⟨t, k, j, _, _, ?_, e2, fun ε => ?_, fun ε => ?_, G⟩
  · unfold targetTermD
    rw [targetSet_relabel (Γ := realG f p hp sx sy) σV σH (0 : Fin 5) hG.target]
    exact e4
  · rw [ctCoeff_relabel (realG f p hp sx sy) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · rw [couplingFactor_relabel]; rfl

/-- **[P4.h13.reg.c10.c] The class sum** of region terms with one value on every labelling. -/
theorem sum_targetTermD_of_relabel {Γ : CutGraph th.nf} (hc : (labellings Γ).card = Nat.factorial 5 * Nat.factorial 12)
    {ct : CounterTerms th.nf} {T : TargetSubgraph th.nf} {x Q μ : ℝ} {V : ℂ → ℂ}
    (h : ∀ σV σH, targetTermD ct T .F2 x Q μ (Γ.relabel σV σH) =ᶠ[𝓝[≠] 0] V) :
    (fun ε => ∑ Γ' ∈ labellings Γ, targetTermD ct T .F2 x Q μ Γ' ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * V ε := by
  refine sum_labellings_eventuallyEq hc fun σV σH => ?_
  filter_upwards [h σV σH] with ε hε
  have hN : ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero 5) (Nat.factorial_ne_zero 12))
  rw [hε, one_div, inv_mul_cancel_left₀ hN]

end Value

end DISFact.RegionReal
