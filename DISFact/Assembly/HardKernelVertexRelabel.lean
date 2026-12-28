import DISFact.Assembly.HardKernelVertexRight
import DISFact.Assembly.HardKernelRelabelValue
import DISFact.Assembly.RelabelGluon

/-!
# The virtual vertex on either side of the cut, for every labelling (P4.h13, [G.37.V6.check])

* `disEndpoint_unrelabel`: the endpoint value [G.37.E32] of a relabelled graph is that of the pulled-back routing, given the
  same for the numerator; `numerator_uncut_unrelabel` is the statement for the numerator, with an uncut gluon.
* `VertexData.endpoint`: [G.37.E32] on a one-cut graph `realG` with a vertex loop, for every routing, on either side of the cut.
* `disOneLoop_vertex_relabel`: [G.37.E33] on every labelling of `vertexG` and `vertexRG` is `e_f² F_V/(5! 12!)`.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ}

/-! ### Transport of the endpoint value -/

/-- **[P4.h13.u32]** The breakpoint list [G.37.E31] depends on the set of values only. -/
theorem sort_dedup_congr {l l' : List ℝ} (h : ∀ v, v ∈ l ↔ v ∈ l') :
    l.dedup.insertionSort (· ≤ ·) = l'.dedup.insertionSort (· ≤ ·) := by
  have hp : (l.dedup.insertionSort (· ≤ ·)).Perm (l'.dedup.insertionSort (· ≤ ·)) := by
    refine (List.perm_insertionSort _ _).trans (List.Perm.trans ?_ (List.perm_insertionSort _ _).symm)
    exact (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).2 fun v => by
      rw [List.mem_dedup, List.mem_dedup, h]
  exact List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _) hp

/-- **[P4.h13.u33]** The endpoint value [G.37.E32] of a relabelled graph. -/
theorem disEndpoint_unrelabel {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}
    (D : DimReg) (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH))
    (hn : ∀ H : HardSplit (Γ.relabel σV σH), H.dir = 0 → ∀ (η : ℝ) (d : ℂ),
      quarkDISNumerator (Term.base k R) H η d =
        quarkDISNumerator (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d)
    (L : FullLoop Γ) (ε : ℂ) :
    disEndpoint D (Term.base k R) L ε = disEndpoint D (Term.base k R.unrelabel) L ε := by
  have hv : ∀ c : Fin Γ.g.loops → ℤ, virtualLoop D (Term.base k R) L c (quarkDISNumerator (Term.base k R)) ε =
      virtualLoop D (Term.base k R.unrelabel) L c (quarkDISNumerator (Term.base k R.unrelabel)) ε := by
    intro c
    unfold virtualLoop
    refine congrArg (hardMeasure ε * ·) (congrArg List.sum ?_)
    refine congrArg₂ List.map ?_ ?_
    · funext x
      obtain ⟨lo, hi⟩ := x
      dsimp only
      refine congrArg (fun F => DR.endpointDR F (hi - lo) ε) ?_
      funext ε' x'
      refine congrArg (D.integral (FR.transverseDim ε') 0) ?_
      funext _ ρ
      refine congrArg (limUnder (𝓝[>] (0 : ℝ))) ?_
      funext η
      refine integral_congr_ae (Eventually.of_forall fun lm => ?_)
      exact hn (hardPoint L c (lo + x') lm ρ) rfl η (4 - 2 * ε')
    · refine congrArg (fun b : List ℝ => b.zip b.tail) (sort_dedup_congr fun v => ?_)
      simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and]
      constructor
      · rintro ⟨h, hh, rfl⟩
        obtain ⟨h, rfl⟩ := σH.surjective h
        exact ⟨h, hh, rfl⟩
      · rintro ⟨h, hh, rfl⟩
        exact ⟨σH h, hh, rfl⟩
  have hc : ctCoeff (Term.base k R) ε = ctCoeff (Term.base k R.unrelabel) ε :=
    ctCoeff_relabel _ σV σH (Term.base k R) (Term.base k R.unrelabel) rfl ε
  have ho : ctOrderSum (Γ := Γ.relabel σV σH) = ctOrderSum (Γ := Γ) := ctOrderSum_relabel ..
  have hg : (Γ.relabel σV σH).g.gPower = Γ.g.gPower := CutGraph.gPower_relabel ..
  have hs : hardShape (Term.base k R).route = hardShape (Term.base k R.unrelabel).route := hardShape_unrelabel R
  unfold disEndpoint
  rw [hc, ho, hg, hs]
  refine congrArg (oneParticleCut k.Q) (congrArg (ctCoeff (Term.base k R.unrelabel) ε *
    FR.couplingFactor k.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * ·) ?_)
  rcases hardShape (Term.base k R.unrelabel).route with _ | ⟨j, c⟩ | _
  · exact hn ⟨0, L, 0, false⟩ rfl 0 (4 - 2 * ε)
  · exact hv c
  · rfl

/-- **[P4.h13.u34]** What the transport of the numerator needs from a graph `realG` with an uncut gluon (as
[P4.h13.m2], for any gluon coefficient and any `η`). -/
structure LoopChain (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (s : Bool)
    (h1 h2 h3 h4 : Fin 12) : Prop where
  p8 : p 8 = 11
  p11 : p 11 = 8
  p4 : p h4 = 1
  off : ∀ h ∈ [h1, h2, h3, h4], h ≠ 0 ∧ h ≠ 1
  oc : ∀ (k : Kin nf), k.pdf = none → ∀ R : MomentumRouting (realG f p hp s s),
    openChain (Term.base k R) = some [(0 : Fin 12), h1, h2, h3, h4]
  acyc : ∀ h : Fin 12, h ∉ walkQuark (Γ := realG f p hp s s) 12 h
  fix : ∀ h, p h ≠ h
  sym : ∀ (σ : Assign (realG f p hp s s)) (h : Fin 12),
    pairColorFactor σ (p h) = pairColorFactor σ h
  word : ∀ (k : Kin nf) (R : MomentumRouting (realG f p hp s s)) (H : HardSplit (realG f p hp s s)),
    H.dir = 0 → ∀ (η : ℝ) (d c : ℂ), ∃ C w,
      Lead (chainLineD (Term.base k R) H η .metric [(0 : Fin 12), h1, h2, h3, h4]
        [((8 : Fin 12), (c, .label, .label))]) C w ∧
      ∀ m : ℕ, m ≠ 12 → flatMatD H d [(C, w.map (setLab m))] = flatMatD H d [(C, w)] ∧
        flatMatD H d [(C, (w.map (setLab m)).map (photonSub 12))] =
          flatMatD H d [(C, w.map (photonSub 12))]

/-- **[P4.h13.u35]** The numerator [G.37.E28] of a relabelled graph with an uncut gluon in Feynman gauge. -/
theorem numerator_uncut_unrelabel {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {s : Bool}
    {h1 h2 h3 h4 : Fin 12} (D : LoopChain f p hp s h1 h2 h3 h4)
    (σV : Equiv.Perm (Fin (realG f p hp s s).g.nV)) (σH : Equiv.Perm (Fin (realG f p hp s s).g.nH))
    (k : Kin nf) (hk : k.pdf = none) (hG : k.gaugeParam = 1) (R : MomentumRouting ((realG f p hp s s).relabel σV σH))
    (H : HardSplit ((realG f p hp s s).relabel σV σH)) (hH : H.dir = 0) (η : ℝ) (d : ℂ) :
    quarkDISNumerator (Term.base k R) H η d =
      quarkDISNumerator (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  have hcut8 : Canon.isCut (realG f p hp s s) (8 : Fin 12) = false := by
    have h8 := D.p8
    simp [Canon.isCut, h8]
  have hcut11 : Canon.isCut (realG f p hp s s) (11 : Fin 12) = false := by
    have h8 := D.p11
    simp [Canon.isCut, h8]
  have hT : ∀ v : Fin 5, (realG f p hp s s).g.kind v = .target ↔ v = 0 := by
    intro v; fin_cases v <;> simp
  have hoc := D.oc k hk R.unrelabel
  have hoc' := openChain_unrelabel k R (vT := (0 : Fin 5)) (a := (0 : Fin 12)) hT
    (by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter])
    (fun v g => slots_real v _) hoc
  have hgf : ∀ h : Fin 12, (realG f p hp s s).g.field h = .gluon ↔ h = 8 ∨ h = 11 := by
    intro h; fin_cases h <;> simp
  have hgr : gluonReps (Γ := realG f p hp s s) = [(8 : Fin 12)] := by
    refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
    · have : (8 : Fin 12) < p 8 := by rw [D.p8]; decide
      simpa using this
    · intro h _ hh
      rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hh
      rcases (hgf h).1 hh.2 with rfl | rfl
      · rfl
      · have : (11 : Fin 12) < p 11 := hh.1
        rw [D.p11] at this; exact absurd this (by decide)
  obtain ⟨r', hr', hgr'⟩ : ∃ r' : Fin ((realG f p hp s s).relabel σV σH).g.nH,
      (r' = σH (8 : Fin 12) ∨ r' = σH ((realG f p hp s s).g.pair (8 : Fin 12))) ∧
      gluonReps (Γ := (realG f p hp s s).relabel σV σH) =
        [r'] := by
    have hne : σH (8 : Fin 12) ≠ σH (11 : Fin 12) := fun e => by
      have := σH.injective e; exact absurd this (by simp)
    have p8' : ((realG f p hp s s).relabel σV σH).g.pair (σH (8 : Fin 12)) = σH (11 : Fin 12) :=
      (relabel_pair _ σV σH _).trans (congrArg σH D.p8)
    have p11' : ((realG f p hp s s).relabel σV σH).g.pair (σH (11 : Fin 12)) = σH (8 : Fin 12) :=
      (relabel_pair _ σV σH _).trans (congrArg σH D.p11)
    have fl : ∀ h : Fin (realG f p hp s s).g.nH, ((realG f p hp s s).relabel σV σH).g.field (σH h) = .gluon ↔
        h = (8 : Fin 12) ∨ h = (11 : Fin 12) := fun h => by
      rw [relabel_field]; exact hgf h
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · refine ⟨σH (8 : Fin 12), .inl rfl, ?_⟩
      refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
      · rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
        exact ⟨by rw [p8']; exact hlt, (fl _).2 (.inl rfl)⟩
      · intro h _ hh
        obtain ⟨h, rfl⟩ := σH.surjective h
        rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hh
        rcases (fl h).1 hh.2 with rfl | rfl
        · rfl
        · rw [p11'] at hh; exact absurd hh.1 (not_lt.2 hlt.le)
    · refine ⟨σH (11 : Fin 12), .inr (congrArg σH D.p8.symm), ?_⟩
      refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
      · rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq]
        exact ⟨by rw [p11']; exact hlt, (fl _).2 (.inr rfl)⟩
      · intro h _ hh
        obtain ⟨h, rfl⟩ := σH.surjective h
        rw [Bool.and_eq_true, decide_eq_true_iff, beq_iff_eq] at hh
        rcases (fl h).1 hh.2 with rfl | rfl
        · rw [p8'] at hh; exact absurd hh.1 (not_lt.2 hlt.le)
        · rfl
  have hp8 : (realG f p hp s s).g.pair (8 : Fin 12) = (11 : Fin 12) := D.p8
  have hcutr : Canon.isCut ((realG f p hp s s).relabel σV σH) r' = false := by
    rcases hr' with rfl | rfl
    · exact (isCut_relabel _ σV σH _).trans hcut8
    · refine (isCut_relabel _ σV σH _).trans ?_
      rw [hp8]; exact hcut11
  have hside : ((realG f p hp s s).relabel σV σH).side (((realG f p hp s s).relabel σV σH).g.vtx r') = s := by
    rcases hr' with rfl | rfl
    · rw [relabel_vtx, relabel_side]; rfl
    · rw [relabel_vtx, relabel_side, hp8]; rfl
  have hsq : sqD (Term.base k R) H r' =
      sqD (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ (8 : Fin 12) := by
    rcases hr' with rfl | rfl
    · rfl
    · exact sqD_pair_term (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ (8 : Fin 12) rfl
  obtain ⟨a1, a2, hgt⟩ := gluonTermsD_uncut (Term.base k R.unrelabel) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η hcut8
    (fun _ => rfl) hG
  obtain ⟨b1, b2, hgt'⟩ := gluonTermsD_uncut (Term.base k R) H η hcutr (fun _ => rfl) hG
  rw [hside, hsq] at hgt'
  rw [show (realG f p hp s s).side ((realG f p hp s s).g.vtx (8 : Fin 12)) = s from rfl] at hgt
  generalize Chain.sideConj s (-I) / Model.SM.feynmanDenom s (sqD (Term.base k R.unrelabel)
    ⟨H.dir, H.loops, H.lsq, H.extra⟩ (8 : Fin 12)) η = cg at hgt hgt'
  obtain ⟨C, w, hL, hw⟩ := D.word k R.unrelabel ⟨H.dir, H.loops, H.lsq, H.extra⟩ hH η d cg
  obtain ⟨w1, w2⟩ := hw (r' : ℕ) (by have := r'.isLt; exact ne_of_lt this)
  have hL' : Lead (chainLineD (Term.base k R) H η .metric
      [σH (0 : Fin 12), σH h1, σH h2, σH h3, σH h4]
      [(r', (cg, .label, .label))]) C
      (w.map (setLab (r' : ℕ))) := by
    have e := chainLineD_unrelabel_lab k R H η (r := (8 : Fin 12)) rfl (by simp) hr' cg (0 : Fin 12)
      [h1, h2, h3, h4] fun h hh => goodVtx_real D.p8 D.p11 h (D.off h hh).1 (D.off h hh).2
    have h := hL.map (List.map (setLab (r' : ℕ)))
    exact e ▸ h
  have hz' := closedFermionLoops_relabel_of_acyclic σV σH (acyclic_relabel (σV := σV) (σH := σH)
    (fun v g => slots_real v (.quark g)) D.acyc) D.acyc
  rw [quarkDISNumerator_eq_uncut _ H η d hoc' hgr' hgt' hL', quarkDISNumerator_eq_uncut _ _ η d hoc hgr hgt hL, hz']
  have e4 : ((realG f p hp s s).relabel σV σH).g.pair (σH h4) = σH (1 : Fin 12) :=
    (relabel_pair _ σV σH _).trans (congrArg σH D.p4)
  have e4' : (realG f p hp s s).g.pair h4 = (1 : Fin 12) := D.p4
  have hcon := quarkContraction_unrelabel (σV := σV) (σH := σH) (Term.base k R.unrelabel) (Term.base k R) rfl
    (fun v => by fin_cases v <;> rfl) (fun v => by fin_cases v <;> simp) (fun v g => slots_real v g)
    D.fix (fun σ h => D.sym σ h) (0 : Fin 12) (1 : Fin 12)
  rw [e4, e4', hcon]
  congr 2
  change _ • flatMatD (Γ := realG f p hp s s) ⟨H.dir, H.loops, H.lsq, H.extra⟩ d [(C, w.map (setLab (r' : ℕ)))] +
    _ • flatMatD (Γ := realG f p hp s s) ⟨H.dir, H.loops, H.lsq, H.extra⟩ d
      [(C, (w.map (setLab (r' : ℕ))).map (photonSub 12))] = _
  rw [w1, w2]
  rfl

/-! ### The endpoint value for every routing -/

/-- **[P4.h13.u36]** A one-cut graph `realG` with a vertex loop on the side `s`. `tab`, `qt`: coefficients of each line in
terms of the target leg `0`, the loop line `e` and `q`; `u` is a line at the other breakpoint. -/
structure VertexData (f : Fin nf) (p : Fin 12 → Fin 12) (hp : ∀ h, p (p h) = h) (s : Bool) (e u : Fin 12)
    (tab : Fin 12 → ℤ × ℤ) (qt : Fin 12 → ℤ) : Prop where
  dis : (realG f p hp s s).IsDIS
  s0 : (realG f p hp s s).side ((realG f p hp s s).g.vtx (p 0)) = true
  s1 : (realG f p hp s s).side ((realG f p hp s s).g.vtx (p 1)) = false
  route : ∀ R : MomentumRouting (realG f p hp s s), RealRoute f R e tab
  qc : ∀ (R : MomentumRouting (realG f p hp s s)) (h : Fin 12),
    R.qCoeff h = (tab h).1 * R.qCoeff (0 : Fin 12) + (tab h).2 * R.qCoeff e + qt h
  br : ∀ h, (tab h).2 = 0 ∨ (((tab h).2 = 1 ∨ (tab h).2 = -1) ∧ ((tab h).1 = qt h ∨ (tab h).1 = qt h + (tab h).2))
  te : tab e = (0, 1) ∧ qt e = 0
  tu : tab u = (0, 1) ∧ qt u = -1
  cut : ∃ x, cutReps (Γ := realG f p hp s s) = [x]
  ins : ∀ R : MomentumRouting (realG f p hp s s), externalInsertion R = false ∧
    ∀ t : Term (realG f p hp s s), t.route = R → onShellInsertion t = false
  num : ∀ kin : Kin nf, kin.pdf = none → kin.gaugeParam = 1 → ∀ (R : MomentumRouting (realG f p hp s s))
    (H : HardSplit (realG f p hp s s)), H.dir = 0 → ∀ (η : ℝ) (ε : ℂ) (Q X m ρ : ℝ) (l : LC),
    kin.q = photonMom 1 0 1 Q → l.plus = X → l.minus = m → ‖l.perp‖ ^ 2 = ρ ^ 2 →
    lineMomentum R kin.q (0 : Fin 12) H.loops = momentum 1 →
    lineMomentum R kin.q e H.loops = lcAdd (lcAdd (momentum 1) (lcZsmul 1 kin.q)) (lcZsmul (-1) l) →
    quarkDISNumerator (Term.base kin R) H η (4 - 2 * ε) = realPre (kin.charge f) *
      (sgI s * (photonSplit (4 - 2 * ε) (momentum 1) kin.q kin.Q kin.i).1) * vertexM s Q X (ρ ^ 2) ε η m

section Value

variable {f : Fin nf} {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {sx sy : Bool} {e : Fin 12}
  {tab : Fin 12 → ℤ × ℤ} {qt : Fin 12 → ℤ}

/-- **[P4.h13.u37]** Every line momentum in terms of the target leg, the loop line and `q`. -/
theorem lineMomentum_lin {R : MomentumRouting (realG f p hp sx sy)} (hr : RealRoute f R e tab)
    (hq : ∀ h : Fin 12, R.qCoeff h = (tab h).1 * R.qCoeff (0 : Fin 12) + (tab h).2 * R.qCoeff e + qt h)
    (q : LC) (h : Fin 12) (M : FullLoop (realG f p hp sx sy)) :
    lineMomentum R q h M = lcAdd (lcAdd (lcZsmul (tab h).1 (lineMomentum R q (0 : Fin 12) M))
      (lcZsmul (tab h).2 (lineMomentum R q e M))) (lcZsmul (qt h) q) := by
  have hc := fun k => hr.eq h k
  have hqh := hq h
  generalize tab h = v at hc hqh ⊢
  generalize qt h = w at hqh ⊢
  simp only [lineMomentum, lcAdd, lcZsmul, zlin, LC.mk.injEq, hc, hqh]
  push_cast
  refine ⟨?_, ?_, ?_⟩
  · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  · simp only [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring
  · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]; module

/-- **[P4.h13.u38]** The two breakpoints. -/
theorem break_aux (a b w σ s : ℝ) (hb : b = 1 ∨ b = -1) (hσ : σ = 1 ∨ σ = -1) :
    (a = w → -(a * 1 + b * s + w * (-1)) / (b * σ) = -σ * s) ∧
      (a = w + b → -(a * 1 + b * s + w * (-1)) / (b * σ) = -σ * (1 + s)) := by
  rcases hb with rfl | rfl <;> rcases hσ with rfl | rfl <;> constructor <;> rintro rfl <;> ring

end Value

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6400000 in
/-- **[P4.h13.u39.all] The endpoint value** [G.37.E32] of a vertex loop on either side of the cut, for every routing. -/
theorem VertexData.endpoint_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) {f : Fin th.nf} (hG : th.gaugeParam = 1)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {s : Bool} {e u : Fin 12} {tab : Fin 12 → ℤ × ℤ} {qt : Fin 12 → ℤ}
    (D : VertexData f p hp s e u tab qt) (R : MomentumRouting (realG f p hp s s))
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) {L : FullLoop (realG f p hp s s)}
    (hL0 : lineMomentum R (photonMom 1 0 1 Q) (0 : Fin 12) L = momentum 1) (hLp : ∀ j, (L j).perp = 0) :
    disEndpoint radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos) L ε =
      partonicTreeDelta (realG f p hp s s)
        (bornWeight sf * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
  classical
  have hr := D.route R
  obtain ⟨j, c, hshape, hac, hbc⟩ := hr.exists_hardShape
  set t := disTerm th ct R sf Q μ 1 hQ one_pos with ht
  have hq : t.kin.q = photonMom 1 0 1 Q := disTerm_q th ct R sf Q μ 1 hQ one_pos
  have hpm : ∀ (h : Fin 12) (M : FullLoop (realG f p hp s s)),
      t.propMom h M = lineMomentum R (photonMom 1 0 1 Q) h M := fun h M => by
    rw [← hq]; exact propMom_base t.kin R h M
  have hlin := lineMomentum_lin hr (D.qc R) (photonMom 1 0 1 Q)
  -- the slopes
  set σ : ℤ := R.loopCoeff e i0 * c i0 + R.loopCoeff e i1 * c i1 with hσ
  have hsl : ∀ h : Fin 12, (∑ k, R.loopCoeff h k * c k) = (tab h).2 * σ := by
    intro h
    rw [(two_loops f).2.2.1 fun k => R.loopCoeff h k * c k, hr.eq h i0, hr.eq h i1]
    generalize tab h = v
    linear_combination v.1 * hac - v.2 * hσ
  set s0 : LC := lineMomentum R (photonMom 1 0 1 Q) e L with hs0
  have hσR : (σ : ℝ) = 1 ∨ (σ : ℝ) = -1 := by rcases hbc with h | h <;> rw [h] <;> simp
  have hσne : σ ≠ 0 := by rcases hbc with h | h <;> rw [h] <;> decide
  have hs0p : s0.perp = 0 := by
    rw [hs0]; simp [lineMomentum, lcAdd, zlin, lcZsmul, hLp, photonMom_eq]
  -- the two breakpoints
  let bp : Fin 12 → ℝ := fun h => -(t.propMom h L).plus / ((∑ k, t.route.loopCoeff h k * c k : ℤ) : ℝ)
  have hbe : ∀ h : Fin 12, bp h = -(((tab h).1 : ℝ) * 1 + ((tab h).2 : ℝ) * s0.plus + (qt h : ℝ) * (-1)) /
      (((tab h).2 : ℝ) * (σ : ℝ)) := by
    intro h
    have e1 : bp h = -(lineMomentum R (photonMom 1 0 1 Q) h L).plus / ((∑ k, R.loopCoeff h k * c k : ℤ) : ℝ) := by
      change -(t.propMom h L).plus / _ = _
      rw [hpm]
      rfl
    rw [e1, hsl h, hlin h L, hL0, ← hs0, photonMom_eq]
    simp only [lcAdd, lcZsmul, momentum]
    push_cast
    rfl
  have hbp : ∀ h : Fin 12, (∑ k, R.loopCoeff h k * c k) ≠ 0 →
      bp h = -(σ : ℝ) * s0.plus ∨ bp h = -(σ : ℝ) * (1 + s0.plus) := by
    intro h hh
    rw [hsl h] at hh
    rcases D.br h with hb | ⟨hb, hw⟩
    · rw [hb, zero_mul] at hh; exact absurd rfl hh
    · have hbR : ((tab h).2 : ℝ) = 1 ∨ ((tab h).2 : ℝ) = -1 := by
        rcases hb with h | h <;> rw [h] <;> simp
      have hx := break_aux ((tab h).1 : ℝ) ((tab h).2 : ℝ) (qt h : ℝ) (σ : ℝ) s0.plus hbR hσR
      rw [hbe h]
      rcases hw with hw | hw
      · exact .inl (hx.1 (by exact_mod_cast hw))
      · exact .inr (hx.2 (by exact_mod_cast hw))
  have hlist : ∀ v : ℝ, v ∈ ((List.finRange (realG f p hp s s).g.nH).filter
      (fun h => (∑ k, t.route.loopCoeff h k * c k : ℤ) != 0)).map bp ↔
      v = -(σ : ℝ) * s0.plus ∨ v = -(σ : ℝ) * (1 + s0.plus) := by
    intro v
    rw [List.mem_map]
    constructor
    · rintro ⟨h, hh, rfl⟩
      rw [List.mem_filter, bne_iff_ne] at hh
      exact hbp h hh.2
    · have e2 : bp e = -(σ : ℝ) * s0.plus := by
        rw [hbe e, D.te.1, D.te.2]
        exact (break_aux _ _ _ _ _ (by simp) hσR).1 (by simp)
      have e6 : bp u = -(σ : ℝ) * (1 + s0.plus) := by
        rw [hbe u, D.tu.1, D.tu.2]
        exact (break_aux _ _ _ _ _ (by simp) hσR).2 (by simp)
      rintro (rfl | rfl)
      · refine ⟨e, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, e2⟩
        rw [bne_iff_ne]; change (∑ k, R.loopCoeff e k * c k) ≠ 0
        rw [hsl, D.te.1]; simpa using hσne
      · refine ⟨u, List.mem_filter.2 ⟨List.mem_finRange _, ?_⟩, e6⟩
        rw [bne_iff_ne]; change (∑ k, R.loopCoeff u k * c k) ≠ 0
        rw [hsl, D.tu.1]; simpa using hσne
  -- the integrand at `l⁺ = X`
  have hsp : (photonSplit (4 - 2 * ε) (momentum 1) t.kin.q t.kin.Q t.kin.i).1 = bornWeight sf * (2 / (2 - 2 * ε)) := by
    have h := photonSplit_all sf one_pos hQ h1
    rw [hq]
    refine (congrArg Prod.fst h).trans (photonA_one sf ε)
  have hin : ∀ (lp X : ℝ), 0 < X → X < 1 → X = -(s0.plus + (σ : ℝ) * lp) →
      radialDimReg.integral (FR.transverseDim ε) 0 (fun _ ρ => limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
        ∫ lm : ℝ, quarkDISNumerator t (hardPoint L c lp lm ρ) η (4 - 2 * ε)) =
      realPre (th.charge f) * (sgI s * (bornWeight sf * (2 / (2 - 2 * ε)))) * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε)) *
        PartonicV.vertexXIntegrand radialDimReg (Q ^ 2) ε X := by
    intro lp X hX0 hX1 hX
    refine radialDimReg_vertexM s hQ hX0 hX1 h0 h1 _ fun ρ hρ => ?_
    have hη : ∀ η : ℝ, (∫ lm : ℝ, quarkDISNumerator t (hardPoint L c lp lm ρ) η (4 - 2 * ε)) =
        realPre (th.charge f) * (sgI s * (bornWeight sf * (2 / (2 - 2 * ε)))) * ∫ lm : ℝ, vertexM s Q X (ρ ^ 2) ε η lm := by
      intro η
      have hpt : ∀ lm : ℝ, quarkDISNumerator t (hardPoint L c lp lm ρ) η (4 - 2 * ε) =
          realPre (th.charge f) * (sgI s * (bornWeight sf * (2 / (2 - 2 * ε)))) *
            vertexM s Q X (ρ ^ 2) ε η (Q ^ 2 / 2 - s0.minus - (σ : ℝ) * lm) := by
        intro lm
        set H := hardPoint L c lp lm ρ with hH
        have hP0 : lineMomentum R (photonMom 1 0 1 Q) (0 : Fin 12) H.loops = momentum 1 := by
          rw [hH, lineMomentum_hardPoint, hL0, (two_loops f).2.2.1 fun k => R.loopCoeff (0 : Fin 12) k * c k]
          have hac' : R.loopCoeff (0 : Fin 12) i0 * c i0 + R.loopCoeff (0 : Fin 12) i1 * c i1 = 0 := hac
          rw [hac']
          simp [lcAdd, lcZsmul, momentum]
        have hP2 : lineMomentum R (photonMom 1 0 1 Q) e H.loops =
            lcAdd s0 (lcZsmul σ ⟨lp, lm, EuclideanSpace.single 0 ρ⟩) := by
          rw [hH, lineMomentum_hardPoint, hsl, D.te.1, one_mul]
        let l : LC := lcAdd (lcAdd (momentum 1) (lcZsmul 1 (photonMom 1 0 1 Q)))
          (lcZsmul (-1) (lcAdd s0 (lcZsmul σ ⟨lp, lm, EuclideanSpace.single 0 ρ⟩)))
        have hσ2 : (σ : ℝ) ^ 2 = 1 := by rcases hσR with e | e <;> rw [e] <;> norm_num
        have hn := D.num t.kin rfl hG R H rfl η ε Q X (Q ^ 2 / 2 - s0.minus - (σ : ℝ) * lm) ρ l hq
          (by simp [l, lcAdd, lcZsmul, momentum, photonMom_eq]; rw [hX]; ring)
          (by simp [l, lcAdd, lcZsmul, momentum, photonMom_eq]; ring)
          (by
            have : l.perp = -((σ : ℝ) • EuclideanSpace.single 0 ρ) := by
              simp [l, lcAdd, lcZsmul, momentum, photonMom_eq, hs0p]
            rw [this, norm_neg, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hσ2, one_mul]
            simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two])
          (by rw [hq]; exact hP0) (by rw [hq, hP2]; exact lc_two _ _ _)
        rw [hsp] at hn
        exact hn
      simp only [hpt]
      rw [integral_const_mul, integral_shift (g := fun m => vertexM s Q X (ρ ^ 2) ε η m) _ hbc]
    simp only [hη]
    have ht' := tendsto_vertexM s hQ hX0 hX1 (pow_pos hρ 2) ε
    rw [(ht'.const_mul _).limUnder_eq, ht'.limUnder_eq]
  -- the `x` integral
  have hloop : virtualLoop radialDimReg t L c (quarkDISNumerator t) ε = hardMeasure ε *
      (realPre (th.charge f) * (sgI s * (bornWeight sf * (2 / (2 - 2 * ε)))) * (-8 * Real.pi * sgI s * Q ^ 2 * (1 - ε)) *
        DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg (Q ^ 2)) 1 ε) := by
    unfold virtualLoop
    refine congrArg (hardMeasure ε * ·) ?_
    rcases hσR with e | e
    · have hb := breakpoints_two (lo := -(σ : ℝ) * (1 + s0.plus)) (hi := -(σ : ℝ) * s0.plus)
        (by rw [e]; linarith) (fun v => (hlist v).trans or_comm)
      dsimp only
      change ((_ : List (ℝ × ℝ)).map _).sum = _
      erw [hb]
      simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [show -(σ : ℝ) * s0.plus - -(σ : ℝ) * (1 + s0.plus) = 1 by rw [e]; ring]
      exact endpoint_vertex_reflect (pow_pos hQ 2) h0 h1 _ fun x hx =>
        hin _ (1 - x) (by linarith [hx.2]) (by linarith [hx.1]) (by rw [e]; ring)
    · have hb := breakpoints_two (lo := -(σ : ℝ) * s0.plus) (hi := -(σ : ℝ) * (1 + s0.plus))
        (by rw [e]; linarith) hlist
      dsimp only
      change ((_ : List (ℝ × ℝ)).map _).sum = _
      erw [hb]
      simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      rw [show -(σ : ℝ) * (1 + s0.plus) - -(σ : ℝ) * s0.plus = 1 by rw [e]; ring]
      exact endpoint_vertex_const (pow_pos hQ 2) h0 h1 _ fun x hx =>
        hin _ x hx.1 hx.2 (by rw [e]; ring)
  -- normalization
  have hctc : ctCoeff t ε = 1 := by simp [ctCoeff, Fin.prod_univ_succ, VertexKind.ctOrder]
  have hcto : ctOrderSum (Γ := realG f p hp s s) = 0 := by simp [ctOrderSum, Fin.sum_univ_succ, VertexKind.ctOrder]
  have hgp : (realG f p hp s s).g.gPower = 2 := by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower]
  have hsh : hardShape t.route = .one j c := hshape
  have hne : (1 - ε : ℂ) ≠ 0 := by
    intro h
    have := SE.re_lt_one_of_norm_lt_one h1
    have h' := congrArg Complex.re h
    simp at h'; linarith
  have h22 : (2 - 2 * ε : ℂ) = 2 * (1 - ε) := by ring
  have hQC : (Q : ℂ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hc2 : FR.couplingFactor t.kin.μ ε (2 - 2 * 0) = FR.couplingSqFactor μ ε := by
    change FR.couplingFactor μ ε 2 = _
    simp [FR.couplingFactor, FR.couplingSqFactor]
  unfold disEndpoint
  rw [hsh]
  dsimp only
  rw [hloop, hctc, hcto, hgp, hc2]
  simp only [oneParticleCut, partonicTreeDelta, CoeffFn.mk.injEq, and_self, and_true]
  change 2 * (Real.pi : ℂ) * _ / (Q : ℂ) ^ 2 = _ / ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ))
  have hJ := sgI_sq s
  simp only [PartonicV.vertexFormFactor, realPre, hardMeasure, FR.loopFactor, FR.CF_eq, h22]
  generalize bornWeight sf = w
  generalize sgI s = J at hJ ⊢
  generalize DR.endpointDR (PartonicV.vertexXIntegrand radialDimReg (Q ^ 2)) 1 ε = E
  generalize ((2 * Real.pi : ℂ) ^ (4 - 2 * ε)) = P
  generalize FR.couplingSqFactor μ ε = m
  generalize ((Nat.factorial 5 : ℂ) * (Nat.factorial 12 : ℂ)) = F
  simp only [div_eq_mul_inv, mul_inv]
  have hQ2 : (Q : ℂ) ^ 2 * ((Q : ℂ) ^ 2)⁻¹ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hQC)
  have he2 : (1 - ε) * (1 - ε)⁻¹ = 1 := mul_inv_cancel₀ hne
  linear_combination (128 / 3 * (Real.pi : ℂ) ^ 3 * m * w * P⁻¹ * F⁻¹ * (th.charge f : ℂ) ^ 2 * E) *
    ((1 - ε) * (1 - ε)⁻¹ * hQ2 + he2) -
    (128 / 3 * (Real.pi : ℂ) ^ 3 * m * w * P⁻¹ * F⁻¹ * (th.charge f : ℂ) ^ 2 * E *
      ((Q : ℂ) ^ 2 * ((Q : ℂ) ^ 2)⁻¹) * ((1 - ε) * (1 - ε)⁻¹)) * hJ

/-- **[P4.h13.u39] The endpoint value** [G.37.E32] of a vertex loop on either side of the cut, for every routing. -/
theorem VertexData.endpoint (th : QCDTheory) (ct : CounterTerms th.nf) {f : Fin th.nf} (hG : th.gaugeParam = 1)
    {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {s : Bool} {e u : Fin 12} {tab : Fin 12 → ℤ × ℤ} {qt : Fin 12 → ℤ}
    (D : VertexData f p hp s e u tab qt) (R : MomentumRouting (realG f p hp s s))
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0) (h1 : ‖ε‖ < 1) {L : FullLoop (realG f p hp s s)}
    (hL0 : lineMomentum R (photonMom 1 0 1 Q) (0 : Fin 12) L = momentum 1) (hLp : ∀ j, (L j).perp = 0) :
    disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε =
      partonicTreeDelta (realG f p hp s s)
        ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
  simpa only [bornWeight_F2, one_mul] using VertexData.endpoint_all .F2 th ct hG D R μ hQ h0 h1 hL0 hLp

/-- **[P4.h13.u40.all] Every labelling** of a vertex-loop graph has the value `e_f² F_V/(5! 12!)` [G.37.E33]. -/
theorem VertexData.disOneLoop_relabel_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) {f : Fin th.nf}
    (hG : th.gaugeParam = 1) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {s : Bool} {e u : Fin 12}
    {tab : Fin 12 → ℤ × ℤ} {qt : Fin 12 → ℤ} (D : VertexData f p hp s e u tab qt) {h1' h2' h3' h4' : Fin 12}
    (E : LoopChain f p hp s h1' h2' h3' h4') (σV : Equiv.Perm (Fin (realG f p hp s s).g.nV))
    (σH : Equiv.Perm (Fin (realG f p hp s s).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) :
    disOneLoop th radialDimReg ct (.quark f) ((realG f p hp s s).relabel σV σH) sf Q μ ε =
      partonicTreeDelta ((realG f p hp s s).relabel σV σH)
        (bornWeight sf * ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε)) := by
  classical
  have hT : ∀ h : Fin (realG f p hp s s).g.nH, (realG f p hp s s).g.kind ((realG f p hp s s).g.vtx h) =
      .target ↔ h = (0 : Fin 12) ∨ h = (1 : Fin 12) := by
    intro h; fin_cases h <;> simp
  have hlegs : partonicTreeLegs ((realG f p hp s s).relabel σV σH) (.quark f) :=
    (partonicTreeLegs_relabel (.quark f) σV σH).2 (legs_real f D.s0 D.s1)
  have hD' := D.dis.relabel σV σH
  obtain ⟨R, hR⟩ := exists_routing_relabel D.dis.wf (Nat.zero_lt_succ 4)
    (by simp [qSource, Fin.sum_univ_succ]) (Canon.hasCutWilson_eq_false_of_isDIS D.dis.1) σV σH
  have hr := D.route R.unrelabel
  have hext : externalInsertion R = false := (externalInsertion_unrelabel R).trans (D.ins R.unrelabel).1
  have hon : ∀ t : Term ((realG f p hp s s).relabel σV σH), t.route = R → onShellInsertion t = false := by
    rintro t rfl
    have e1 : onShellInsertion t = onShellInsertion (Term.base t.kin t.route) := rfl
    rw [e1, onShellInsertion_unrelabel]
    exact (D.ins t.route.unrelabel).2 (Term.base t.kin t.route.unrelabel) rfl
  obtain ⟨x, hcut⟩ : ∃ x, cutReps (Γ := (realG f p hp s s).relabel σV σH) = [x] := by
    have hperm := cutReps_relabel_perm (Γ := realG f p hp s s) (σV := σV) (σH := σH)
    obtain ⟨x, hx⟩ := D.cut
    rw [hx] at hperm
    exact List.length_eq_one_iff.1 hperm.length_eq
  obtain ⟨L, hL, hL0, hLp⟩ := hr.externalPoint D.s0 D.s1 (photonMom 1 0 1 Q) (by rw [photonMom_eq])
  have hL' : PartonicEval.externalPoint R (photonMom 1 0 1 Q) =
      some ((σH (0 : Fin 12) : Fin ((realG f p hp s s).relabel σV σH).g.nH), σH (1 : Fin 12), L) := by
    have hTr : ∀ h, ((realG f p hp s s).relabel σV σH).g.kind (((realG f p hp s s).relabel σV σH).g.vtx h) =
        .target ↔ h = σH (0 : Fin 12) ∨ h = σH (1 : Fin 12) := by
      intro h
      obtain ⟨h, rfl⟩ := σH.surjective h
      have e : ((realG f p hp s s).relabel σV σH).g.kind
          (((realG f p hp s s).relabel σV σH).g.vtx (σH h)) =
          (realG f p hp s s).g.kind ((realG f p hp s s).g.vtx h) := by
        rw [relabel_vtx, relabel_kind]
      rw [e]
      exact (hT h).trans (or_congr σH.injective.eq_iff.symm σH.injective.eq_iff.symm)
    have hfind : ∃ k, (List.finRange (realG f p hp s s).g.loops).find? (fun k =>
        R.unrelabel.loopCoeff (0 : Fin 12) k == 1 || R.unrelabel.loopCoeff (0 : Fin 12) k == -1) = some k ∧
        L = pinExternal R.unrelabel (photonMom 1 0 1 Q) (momentum 1) (0 : Fin 12) k fun _ => ⟨0, 0, 0⟩ := by
      rcases hf : (List.finRange (realG f p hp s s).g.loops).find? (fun k =>
          R.unrelabel.loopCoeff (0 : Fin 12) k == 1 || R.unrelabel.loopCoeff (0 : Fin 12) k == -1) with _ | k
      · exfalso
        obtain ⟨hdet, b0, b1⟩ := hr.det
        rw [List.find?_eq_none] at hf
        have f0 := hf i0 (List.mem_finRange _)
        have f1 := hf i1 (List.mem_finRange _)
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at f0 f1
        have z0 : R.unrelabel.loopCoeff (0 : Fin 12) i0 = 0 := by omega
        have z1 : R.unrelabel.loopCoeff (0 : Fin 12) i1 = 0 := by omega
        rw [z0, z1] at hdet
        omega
      · refine ⟨k, rfl, ?_⟩
        have h := externalPoint_unique R.unrelabel (photonMom 1 0 1 Q) hT D.s0 D.s1 hf
        rw [hL] at h
        exact (Prod.ext_iff.1 (Prod.ext_iff.1 (Option.some.inj h)).2).2
    obtain ⟨k, hk, hLk⟩ := hfind
    have h := externalPoint_unique R (photonMom 1 0 1 Q) hTr
      (by erw [relabel_pair, relabel_vtx, relabel_side]; exact D.s0)
      (by erw [relabel_pair, relabel_vtx, relabel_side]; exact D.s1) hk
    rw [h, hLk]
    rfl
  rw [disOneLoop_one_all sf ct f hR hD' hlegs hext hon hcut μ hQ ε hL']
  refine (disEndpoint_unrelabel (Γ := realG f p hp s s) radialDimReg
    (disTerm th ct R sf Q μ 1 hQ one_pos).kin R (fun H hH η d => ?_) L ε).trans ?_
  · exact numerator_uncut_unrelabel E σV σH _ rfl hG R H hH η d
  · exact D.endpoint_all sf th ct hG R.unrelabel μ hQ h0 h1 hL0 hLp

/-- **[P4.h13.u40] Every labelling** of a vertex-loop graph has the value `e_f² F_V/(5! 12!)` [G.37.E33]. -/
theorem VertexData.disOneLoop_relabel (th : QCDTheory) (ct : CounterTerms th.nf) {f : Fin th.nf}
    (hG : th.gaugeParam = 1) {p : Fin 12 → Fin 12} {hp : ∀ h, p (p h) = h} {s : Bool} {e u : Fin 12}
    {tab : Fin 12 → ℤ × ℤ} {qt : Fin 12 → ℤ} (D : VertexData f p hp s e u tab qt) {h1' h2' h3' h4' : Fin 12}
    (E : LoopChain f p hp s h1' h2' h3' h4') (σV : Equiv.Perm (Fin (realG f p hp s s).g.nV))
    (σH : Equiv.Perm (Fin (realG f p hp s s).g.nH)) {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h0 : ε ≠ 0)
    (h1 : ‖ε‖ < 1) :
    disOneLoop th radialDimReg ct (.quark f) ((realG f p hp s s).relabel σV σH) .F2 Q μ ε =
      partonicTreeDelta ((realG f p hp s s).relabel σV σH)
        ((th.charge f : ℂ) ^ 2 * PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) ε) := by
  simpa only [bornWeight_F2, one_mul] using VertexData.disOneLoop_relabel_all .F2 th ct hG D E σV σH μ hQ h0 h1

end DISFact.HardKernelReal
