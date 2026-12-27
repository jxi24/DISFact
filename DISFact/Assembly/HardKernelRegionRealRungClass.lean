import DISFact.Assembly.HardKernelRegionRealRungValue

/-!
# [P4.h13.reg.c7] The region term `T_{T} Γ` of the rung on every labelling, and the class sum

Existence of a `LoopRoute` for every labelling of the rung, transport of the form [P4.h13.reg.b.d13] to the labelling,
and the value: `x` times the convolution of `disOneLoop … (ladderG f)` with the bare tree PDF.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim

/-! ### Routing -/

section Route

variable {nf : ℕ} {f : Fin nf}

/-- **[P4.h13.reg.c7.h1]** On the rung the coordinate lines of a [P4.h13.reg.c3.d1] routing follow from the coefficients:
that of the gluon loop is the gluon, that of the target loop is not the cut quark line. -/
theorem loopRoute_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops} (ne : k ≠ j)
    (all : ∀ i, i = k ∨ i = j) (pk : R.loopCoeff (0 : Fin 12) k = 1 ∨ R.loopCoeff (0 : Fin 12) k = -1)
    (pj : R.loopCoeff (0 : Fin 12) j = 0) (gk : R.loopCoeff (8 : Fin 12) k = 0)
    (gj : R.loopCoeff (8 : Fin 12) j = 1 ∨ R.loopCoeff (8 : Fin 12) j = -1) (q0 : R.qCoeff (0 : Fin 12) = 0)
    (q8 : R.qCoeff (8 : Fin 12) = 0) : LoopRoute R (2 : Fin 12) k j := by
  have hr := (route_ladder R).eq
  have key : ∀ e : Fin 12,
      (R.loopCoeff e k = 0 → e = 8 ∨ e = 11) ∧ (R.loopCoeff e j = 0 → e ≠ 2 ∧ e ≠ 5) := by
    have a8 := hr 8 k
    have b8 := hr 8 j
    simp at a8 b8
    intro e
    have a := hr e k
    have b := hr e j
    fin_cases e <;> simp at a b ⊢ <;> omega
  have hc : ∀ i i', R.loopCoeff (R.coord i) i' = Pi.single (M := fun _ => ℤ) i 1 i' := fun i i' =>
    congrFun (R.coord_loop i) i'
  have cj : R.coord j = (8 : Fin 12) ∨ R.coord j = (11 : Fin 12) :=
    (key (R.coord j)).1 ((hc j k).trans (Pi.single_eq_of_ne ne _))
  have ck := (key (R.coord k)).2 ((hc k j).trans (Pi.single_eq_of_ne ne.symm _))
  refine { ne := ne, all := all, pk := pk, pj := pj, gk := gk, gj := gj, q0 := q0, q8 := q8, cg := cj, cq := ?_ }
  intro i
  rcases all i with rfl | rfl
  · exact ck
  · rcases cj with e | e <;> rw [e]
    · exact (by decide : (8 : Fin 12) ≠ 2 ∧ (8 : Fin 12) ≠ 5)
    · exact (by decide : (11 : Fin 12) ≠ 2 ∧ (11 : Fin 12) ≠ 5)

/-- **[P4.h13.reg.c7.a] Every routing [GE.7] of a labelling of the rung** is a `LoopRoute` for the cut quark `2`. -/
theorem exists_loopRoute_ladder (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH))
    {R' : MomentumRouting ((ladderG f).relabel σV σH)} (hR : routing ((ladderG f).relabel σV σH) = some R') :
    ∃ k j, LoopRoute R'.unrelabel (2 : Fin 12) k j := by
  have key : ∀ (Γ : CutGraph nf) (h : ladderRep f false = Γ) (σV : Equiv.Perm (Fin Γ.g.nV))
      (σH : Equiv.Perm (Fin Γ.g.nH)) (R' : MomentumRouting (Γ.relabel σV σH)),
      routing (Γ.relabel σV σH) = some R' → ∃ k j : Fin Γ.g.loops, k ≠ j ∧ (∀ i, i = k ∨ i = j) ∧
        (R'.unrelabel.loopCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (0 : Fin 12)) k = 1 ∨
          R'.unrelabel.loopCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (0 : Fin 12)) k = -1) ∧
        R'.unrelabel.loopCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (0 : Fin 12)) j = 0 ∧
        R'.unrelabel.loopCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12)) k = 0 ∧
        (R'.unrelabel.loopCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12)) j = 1 ∨
          R'.unrelabel.loopCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12)) j = -1) ∧
        R'.unrelabel.qCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (0 : Fin 12)) = 0 ∧
        R'.unrelabel.qCoeff (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12)) = 0 := by
    rintro _ rfl σV σH R' hR
    obtain ⟨k, j, h⟩ := exists_ladderRoute σV σH hR
    exact ⟨k, j, h.ne, h.all, h.pk, h.pj, h.gk, h.gj, h.q0, h.q8⟩
  obtain ⟨k, j, a1, a2, a3, a4, a5, a6, a7, a8⟩ := key _ (graph_eq f f).1 σV σH R' hR
  exact ⟨k, j, loopRoute_ladder a1 a2 a3 a4 a5 a6 a7 a8⟩

/-- **[P4.h13.reg.c7.h2]** The rung has one gluon line on one open chain [R.15a.3.p2.v59w]. -/
theorem ladderG_oneGluonChain (f : Fin nf) :
    OneGluonChain (ladderG f) (0 : Fin 5) (8 : Fin 12) [(0 : Fin 12), 6, 2, 4, 9] := by
  have key : ∀ (Γ : CutGraph nf) (h : ladderRep f false = Γ),
      OneGluonChain Γ (cast (congrArg (fun G : CutGraph nf => Fin G.g.nV) h) (0 : Fin 5))
        (cast (congrArg (fun G : CutGraph nf => Fin G.g.nH) h) (8 : Fin 12))
        (cast (congrArg (fun G : CutGraph nf => List (Fin G.g.nH)) h) (ladderChain false)) := by
    rintro _ rfl
    exact ladder_oneGluonChain f false
  exact key _ (graph_eq f f).1

/-- **[P4.h13.reg.c7.h3]** The quark attachments of the region `{T}`. -/
theorem ladderG_quarkAttach (f : Fin nf) :
    quarkAttach (ladderG f) ({0} : Finset (Fin 5)) true = {(0 : Fin 12)} ∧
      quarkAttach (ladderG f) ({0} : Finset (Fin 5)) false = {(1 : Fin 12)} := by
  constructor <;> ext h <;> fin_cases h <;>
    simp only [quarkAttach, CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton] <;>
    simp (config := {decide := true}) [CutGraph.isQuarkLike]

end Route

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
      qk := h.qk, gk := h.gk, gj := h.gj, gq := h.gq, hard := h.hard, pq := h.pq, pg := h.pg, lg := hlg, lq := h.lq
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

/-- **[P4.h13.reg.c7.c] The limit value of the hard factor** is `c₀/u + c₁ + c₂ u` with `P⁺ cᵢ` the numerator
coefficients of `disOneLoop … (ladderG f)` [P4.h13.v6]. -/
theorem rungH_zero {P x qm : ℝ} (hP : 0 < P) (hq : 0 < qm) (hx : 0 < x) (C1 C2 : ℂ) {z u : ℝ} (hz : z ∈ Ioo x 1)
    (hu : u ∈ Ioo (0 : ℝ) 1) :
    rungH C1 C2 P x qm 0 (lpOf P x (x / z) u) (ttOf P x qm (x / z) u) =
      C1 * (z * (1 - z)) / (4 * x * P) / u + C2 * (qm * z ^ 2) / (4 * x ^ 2) +
        -(C2 * (qm * z ^ 2) / (4 * x ^ 2)) * u := by
  have hz0 := hx.trans hz.1
  have hξ : x < x / z := by rw [lt_div_iff₀ hz0]; nlinarith [hz.2]
  obtain ⟨h1, h2⟩ := rungG_zero hP hq hx hξ hu.1 hu.2
  unfold rungH
  rw [h1, h2]
  have hPC : (P : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
  have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.1.ne'
  push_cast
  field_simp
  ring

/-- **[P4.h13.reg.c7.h8]** `yInt` is linear in the coefficients. -/
theorem yInt_mul (Q2 z : ℝ) (ε c c0 c1 c2 : ℂ) :
    yInt Q2 z ε (c * c0) (c * c1) (c * c2) = c * yInt Q2 z ε c0 c1 c2 := by unfold yInt; ring

/-- **[P4.h13.reg.c7.d] The bare value [GE.E30] of a term with the hard factor of the rung**, `F₂`: `x` times the
convolution of the one-loop kernel of the rung with the bare tree PDF. -/
theorem termEvalDBare_rung {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    {Γ : CutGraph th.nf} {t : Term Γ} (hk : t.kin = disKin th ct T .F2 x Q μ) (hct : ∀ ε, ctCoeff t ε = 1)
    (hg : ∀ ε, FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) = FR.couplingFactor μ ε 2) {k j : Fin Γ.g.loops} {hq hg' : Fin Γ.g.nH} {a s : ℤ}
    (F : RealForm t k j hq hg' a s T.Pplus x (Q ^ 2 / (2 * x * T.Pplus))
      (fun ε => rungH (rungC1 (disKin th ct T .F2 x Q μ) f T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) ε)
        (rungC2 (disKin th ct T .F2 x Q μ) f T.Pplus x (Q ^ 2 / (2 * x * T.Pplus)) ε) T.Pplus x
          (Q ^ 2 / (2 * x * T.Pplus))) (T.treeQuarkDensity f)) :
    termEvalDBare radialDimReg t =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hP := T.Pplus_pos
  set qm := Q ^ 2 / (2 * x * T.Pplus) with hqmd
  have hqm : 0 < qm := by positivity
  have hQ2 : 2 * qm * (x * T.Pplus) = Q ^ 2 := by rw [hqmd]; field_simp
  set Ker : ℂ → CoeffFn := fun ε => disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε with hKer
  have hfam : PolyFamily Ker 1 := (polyFamily_real th ct f hQ hμ).1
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
    (h0 := fun ε ξ u => rungH (rungC1 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε)
      (rungC2 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε) T.Pplus x qm 0 (lpOf T.Pplus x ξ u) (ttOf T.Pplus x qm ξ u))
    (c0 := fun ε z => rungC1 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε * (z * (1 - z)) / (4 * x * T.Pplus))
    (c1 := fun ε z => rungC2 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε * (qm * z ^ 2) / (4 * x ^ 2))
    (c2 := fun ε z => -(rungC2 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε * (qm * z ^ 2) / (4 * x ^ 2)))
    (Eventually.of_forall fun ε => ⟨realHard_rung hP hqm hx _ _, fun z hz u hu => rungH_zero hP hqm hx _ _ hz hu⟩)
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
      have hplus : (Ker ε).plus z = _ := disOneLoop_ladder th ct f hQ hz0 hz.2 hε0 hε1
      rw [hpdf, hplus, hQ2]
      have hsp := photonSplit_region hP hx hqm hQ2 hε1
      have k1 : (disKin th ct T .F2 x Q μ).Q = Q := rfl
      have k2 : (disKin th ct T .F2 x Q μ).i = .F2 := rfl
      have k3 : (disKin th ct T .F2 x Q μ).charge f = th.charge f := rfl
      have hPC : (T.Pplus : ℂ) ≠ 0 := by exact_mod_cast hP.ne'
      have hxC : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
      have hzC : (z : ℂ) ≠ 0 := by exact_mod_cast hz0.ne'
      have hqC : (qm : ℂ) ≠ 0 := by exact_mod_cast hqm.ne'
      have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
      have hne : (1 - ε : ℂ) ≠ 0 := by
        intro h
        have := SE.re_lt_one_of_norm_lt_one hε1
        have h' := congrArg Complex.re h
        simp at h'; linarith
      have h22 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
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
      have hmain := hCc (w := T.Pplus * loopNorm ε) (v := loopNorm ε * realPre (th.charge f))
        (d0 := (2 * z / (2 - 2 * ε) * (8 * (ε - 1) ^ 2 * (1 - z)) + 8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * 0))
        (d1 := (2 * z / (2 - 2 * ε) * 0 +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * (4 * (1 - ε) * Q ^ 2 / z)))
        (d2 := (2 * z / (2 - 2 * ε) * 0 +
          8 * (3 - 2 * ε) * z ^ 3 / (Q ^ 2 * (2 - 2 * ε)) * (-(4 * (1 - ε) * Q ^ 2 / z))))
        (c0 := rungC1 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε * (z * (1 - z)) / (4 * x * T.Pplus))
        (c1 := rungC2 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε * (qm * z ^ 2) / (4 * x ^ 2))
        (c2 := -(rungC2 (disKin th ct T .F2 x Q μ) f T.Pplus x qm ε * (qm * z ^ 2) / (4 * x ^ 2)))
        (by unfold rungC1; rw [k1, k2, k3, hsp, h22]; field_simp; ring)
        (by unfold rungC2; rw [k1, k2, k3, hsp, h22]; field_simp; ring)
        (by unfold rungC2; rw [k1, k2, k3, hsp, h22]; field_simp; ring)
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

/-- **[P4.h13.reg.c.ladder] The region term `T_{T} Γ` of the rung**, `F₂`, on every labelling: `x` times the convolution
of the one-loop kernel `disOneLoop … (ladderG f)` (which contains the labelling factor) with the bare tree PDF. -/
theorem evalD_ladder_relabel {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf)
    (σV : Equiv.Perm (Fin (ladderG f).g.nV)) (σH : Equiv.Perm (Fin (ladderG f).g.nH)) :
    targetTermD ct T .F2 x Q μ ((ladderG f).relabel σV σH) =ᶠ[𝓝[≠] 0] fun ε => (x : ℂ) *
      conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x := by
  have hD := (isDIS_real f).1
  have hsum : ∑ v, qSource (ladderG f) v = 0 := by
    have key : ∀ g : Fin 5 → ℤ, g 0 + g 1 + g 2 + g 3 + g 4 = 0 → ∑ v, g v = 0 := fun g h => by
      rw [Fin.sum_univ_five]; exact h
    exact key (qSource (ladderG f)) rfl
  obtain ⟨R', hR'⟩ := exists_routing_relabel hD.wf (Nat.succ_pos 4) hsum
    (Canon.hasCutWilson_eq_false_of_isDIS hD.toIsDISBase) σV σH
  obtain ⟨k, j, h⟩ := exists_loopRoute_ladder σV σH hR'
  obtain ⟨t1, t2⟩ := ladderG_quarkAttach f
  obtain ⟨t, l, h1, h2, h3, h4⟩ := evalD_approx_relabel (Γ := ladderG f) radialDimReg (σV := σV) (σH := σH) ({(0 : Fin 5)} : Finset (Fin 5)) t1 t2 ct T .F2 x Q μ
    hR'
  obtain ⟨k1, k2⟩ := factorKin_disKin_q_projectorP ct T .F2 x Q μ
  have F := realForm_ladder h (disKin th ct T .F2 x Q μ) rfl l k1 k2
  unfold targetTermD
  rw [targetSet_relabel (Γ := ladderG f) σV σH (0 : Fin 5) (ladderG_oneGluonChain f).target]
  refine (Filter.EventuallyEq.of_eq h4).trans ?_
  let S : Fin 12 → Fin 12 → Prop := fun a b =>
    (pairOnTargets (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark a b] ||
      (pairCuts (Γ := ladderG f) [(0 : Fin 12), 6, 2, 4, 9] [.quark a b]).isSome) = true
  have hc : PairClass (Γ := ladderG f) S (0 : Fin 5) (8 : Fin 12) t.unrelabel := by
    rw [h3]
    exact (PairClass.base (Γ := ladderG f) S (0 : Fin 5) (8 : Fin 12) _ R'.unrelabel l).approx
      (Finset.mem_singleton_self _) (by simp [hardAttach]) rfl
  have hr : t.unrelabel.route = R'.unrelabel := by rw [h3]; rfl
  have hlg : ∀ i, ltCoeff (cutTerm t i) (Pi.single j 1) (σH (8 : Fin 12)) =
      (R'.unrelabel.loopCoeff (8 : Fin 12) j : ℂ) := by
    intro i
    have e : ({ t.unrelabel with kin := (cutTerm t i).kin } : Term (ladderG f)) =
        realT0 (cutTerm t i).kin R'.unrelabel l := by rw [h3]; rfl
    exact (congrArg (fun u : Term (ladderG f) => ltCoeff u (Pi.single j 1) (8 : Fin 12)) e).trans
      (h.lt (by decide) (cutTerm t i).kin l (by decide))
  have h3' : realT0 (disKin th ct T .F2 x Q μ) R'.unrelabel l = t.unrelabel := h3.symm
  rw [h3'] at F
  have G := F.of_unrelabel (by rw [hr]; exact HardKernelReal.eikCoord_false _ LoopRoute.field_ne)
    (by rw [hr]; exact h.cg) (by rw [hr]; exact h.cq) hlg h1 fun L lsq η d =>
      hc.preIntegrandD (ladderG_oneGluonChain f) (fun _ _ h => h) (by rw [h2]; rfl) ⟨Pi.single j 1, L, lsq, true⟩ rfl η d
  refine termEvalDBare_rung ren ct T hT hx hx1 hQ hμ μr f h2 (fun ε => ?_) (fun ε => ?_) G
  · rw [ctCoeff_relabel (ladderG f) σV σH t t.unrelabel rfl]
    unfold ctCoeff
    refine Finset.prod_eq_one fun v _ => ?_
    change Fin 5 at v
    fin_cases v <;> rfl
  · rw [couplingFactor_relabel]; rfl

/-- **[P4.h13.reg.c.sum] The class sum** of the region terms `T_{T} Γ` over the labellings of the rung. -/
theorem sum_targetTermD_ladder {D : DimReg} (ren : MSbarScheme th D) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (hT : T.CollinearScaling) {x Q μ : ℝ} (hx : 0 < x) (hx1 : x < 1) (hQ : 0 < Q) (hμ : 0 < μ) (μr : ℝ) (f : Fin th.nf) :
    (fun ε => ∑ Γ ∈ labellings (ladderG f), targetTermD ct T .F2 x Q μ Γ ε) =ᶠ[𝓝[≠] 0] fun ε =>
      ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) * ((x : ℂ) *
        conv (disOneLoop th radialDimReg ct (.quark f) (ladderG f) .F2 Q μ ε) (ren.pdfBare T 0 (.quark f) μr ε) x) := by
  refine sum_labellings_eventuallyEq (card_labellings_real f).1 fun σV σH => ?_
  filter_upwards [evalD_ladder_relabel ren ct T hT hx hx1 hQ hμ μr f σV σH] with ε hε
  have hN : ((Nat.factorial 5 * Nat.factorial 12 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.2 (mul_ne_zero (Nat.factorial_ne_zero 5) (Nat.factorial_ne_zero 12))
  rw [hε, one_div, inv_mul_cancel_left₀ hN]

end Value

end DISFact.RegionReal
