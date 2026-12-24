import DISFact.Assembly.UVStruckLabelTerm
import DISFact.Assembly.UVStruckClassSum

/-!
# [R.15a.3.p3.s130]–[R.15a.3.p3.s135] The value of a virtual cut of the struck line in every labelling (B95)

`StruckLab` [R.15a.3.p3.s131] lists what is used of a graph; `seG f left a` [R.15a.3.p3.s133] is the common form of the four
virtual cuts [R.15a.3.p3.s150], with its chain and its only region.
-/

namespace DISFact

open CtGraphs GE MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s130] `hpre` for residue terms** of the class [R.15a.3.p2.v64], pair projection on the target lines
(as [R.15a.3.p2.v65]). -/
theorem preIntegrandD_withRes_unrelabel {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} {T : Fin Γ.g.nV} {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ T r hs)
    {t : Term (Γ.relabel σV σH)} (h : PairClass (fun a b => pairOnTargets hs [.quark a b] = true) T r t.unrelabel)
    (hpdf : t.kin.pdf = none) (ρ : Fin (Γ.relabel σV σH).g.nH → Option (LineRes (Γ.relabel σV σH)))
    (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (t.withRes ρ) H η d = preIntegrandD (t.withRes ρ).unrelabel H.unrelabel η d := by
  have hf : FlipTerm ((t.withRes ρ).withRes fun _ => none) r := ⟨fun _ => rfl, h.lsub, h.gnum, fun hm => h.mark hm.1⟩
  have hb : (t.withRes ρ).blobMap = none := Option.map_eq_none_iff.mp h.blob
  rcases h.proj with h0 | ⟨a, b, hab, h0⟩
  · exact preIntegrandD_unrelabel_res (t.withRes ρ) hG hf hpdf (List.map_eq_nil_iff.mp h0) hb h.vsub H hx η d
  · obtain ⟨p, hp, he⟩ := List.map_eq_singleton_iff.mp h0
    exact preIntegrandD_unrelabel_res_pair (t.withRes ρ) hG hf hpdf (hp.trans (congrArg (fun p => [p])
      (PairProj.eq_of_unrelabel_quark he))) hab hb h.vsub H hx η d

/-- **[R.15a.3.p3.s131] What the value of a virtual cut of the struck line reads of a graph:** the half-edges [P5.V.d2], the
chain with its gluon line, one cut line, `{T}` as the only region with attachments `h0`, `h1`. -/
structure StruckLab {nf : ℕ} (Γ : CutGraph nf) (f : Fin nf) (T p q x y : Fin Γ.g.nV)
    (a b c g l r z w ρ e h0 h1 : Fin Γ.g.nH) (hs : List (Fin Γ.g.nH)) : Prop where
  dis : Γ.IsDIS
  nV : 0 < Γ.g.nV
  src : ∑ v, qSource Γ v = 0
  seen : ∀ σV σH v, qSource Γ v ≠ 0 → SeenQ Γ σV σH Γ.g.nV v
  gP : Γ.g.gPower = 2
  noCt : hasCt (Γ := Γ) = false
  ons : ∀ t : Term Γ, onShellInsertion t = true
  S : StruckGraph Γ f T p q x y a b c g l r
  zw : (z = c ∧ w = a) ∨ (z = a ∧ w = c)
  cz : Canon.isCut Γ z = true
  cw : Canon.isCut Γ w = false
  cb : Canon.isCut Γ b = false
  chain : OneGluonChain Γ T ρ hs
  reps : cutReps (Γ := Γ) = [e]
  reg : Γ.IsRegion {T}
  uniq : ∀ R : Region Γ, R.A = {T}
  aL : quarkAttach Γ {T} true = {h0}
  aR : quarkAttach Γ {T} false = {h1}
  hard : ρ ∉ hardAttach Γ {T}
  onT : pairOnTargets hs [.quark h0 h1] = true

/-- **[R.15a.3.p3.s132] The UV value of every labelling** from the value on the graph itself, for the routings [GE.7] of the
labellings in the old labels (as [R.15a.3.p2.v179]). -/
theorem StruckLab.labellings {Γ : CutGraph th.nf} {f : Fin th.nf} {T p q x y : Fin Γ.g.nV}
    {a b c g l r z w ρ e h0 h1 : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (G : StruckLab Γ f T p q x y a b c g l r z w ρ e h0 h1 hs) (ct : CounterTerms th.nf) (Tg : TargetSubgraph th.nf)
    (i : StructFn) (xB Q μr : ℝ) {W : ℂ → ℂ}
    (h : ∀ (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) (R' : MomentumRouting (Γ.relabel σV σH)),
      canonicalRoutingAvoiding (Γ.relabel σV σH) (Γ.relabel σV σH).regionUnion = some R' →
      ∃ o u, StruckBasis R'.unrelabel a g u o ∧
        let t : Term Γ := { Term.base (disKin th ct Tg i xB Q μr) R'.unrelabel with uvSub := uvSubsOf R'.unrelabel }
        ∀ᶠ ε in 𝓝[≠] (0 : ℂ), struckUVValueD radialDimReg t ε -
          struckUVValueD radialDimReg (pairRegionTerm (.quark h0 h1) {T} t) ε = W ε) :
    ∀ Γ' ∈ CtGraphs.labellings Γ, ∀ᶠ ε in 𝓝[≠] (0 : ℂ), remainderUVValueD radialDimReg th ct Tg Γ' i xB Q μr ε = W ε := by
  classical
  intro Γ' hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  have hW := Canon.hasCutWilson_eq_false_of_isDIS G.dis.toIsDISBase
  obtain ⟨R', hR'⟩ := exists_routing_relabel G.dis.wf G.nV G.src hW σV σH
  obtain ⟨o, u, B, hv⟩ := h σV σH R' (canonical_of_routing_relabel G.dis.wf G.nV G.src hW (G.seen σV σH) hR').1
  have hall : ∀ R : Region Γ, R = ⟨{T}, G.reg⟩ := fun R => Subtype.ext (G.uniq R)
  have h₀ : ∀ t : Term Γ, approxTerm {T} t = Finsupp.single (pairRegionTerm (.quark h0 h1) {T} t) 1 :=
    fun t => approxTerm_eq_quark _ t G.aL G.aR
  have key : remainderUVValueDAt radialDimReg th ct Tg (Γ.relabel σV σH) i xB Q μr R' =
      remainderUVValueDAt radialDimReg th ct Tg Γ i xB Q μr R'.unrelabel := by
    refine remainderUVValueDAt_unrelabel_of_term radialDimReg th ct Tg Γ G.dis.wf σV σH i xB Q μr R'
      (fun t => (t.route = R' ∧ t.kin = disKin th ct Tg i xB Q μr ∧ t.pdfCt = none) ∧
        PairClass (fun a b => pairOnTargets hs [.quark a b] = true) T ρ t.unrelabel)
      ⟨⟨rfl, rfl, rfl⟩, PairClass.base _ T ρ _ R'.unrelabel _⟩ ?_ ?_
    · rintro R t ⟨⟨h1, h2, h3⟩, h4⟩ t' ht'
      obtain ⟨e1, -, e2, -, e3⟩ := approxTerm_support_fields R.A t t' ht'
      refine ⟨⟨e1.trans h1, e2.trans h2, e3.trans h3⟩, ?_⟩
      obtain ⟨R, rfl⟩ := (CutGraph.relabelIso Γ σV σH).regionIso.surjective R
      obtain rfl := hall R
      rw [unrelabel_of_mem_approxTerm (σV := σV) (σH := σH) G.aL G.aR (t := t) (t' := t') ht']
      exact h4.approx (Finset.mem_singleton_self T) G.hard G.onT
    · rintro t ⟨⟨h1, h2, h3⟩, h4⟩
      have hr : t.unrelabel.route = R'.unrelabel :=
        congrArg (fun R : MomentumRouting (Γ.relabel σV σH) => R.unrelabel) h1
      have hk : t.kin.pdf = none := by rw [h2]; rfl
      obtain ⟨t', e1, ⟨r', rfl⟩, e3⟩ := struckSE_unrelabel G.S G.gP G.zw G.cz G.cw G.cb t (hr ▸ B)
      exact termUVValueD_unrelabel_struck radialDimReg t G.reps G.noCt h3 hk (G.ons _) e1 e3
        fun u L lsq η d => preIntegrandD_withRes_unrelabel G.chain h4 hk r' ⟨Pi.single u 1, L, lsq, true⟩ rfl η d
  filter_upwards [hv] with ε hε
  rw [remainderUVValueD_eq_at radialDimReg th ct Tg _ i xB Q μr R' hR', key]
  exact (remainderUVValueDAt_eq_two radialDimReg ct Tg hall h₀ G.noCt G.ons i xB Q μr R'.unrelabel ε).trans hε

/-- **[R.15a.3.p3.s133] Common form of the four virtual cuts of the struck line:** loop left of the cut for `left`, quark flow
for `a`. -/
abbrev seG {nf : ℕ} (f : Fin nf) (left a : Bool) : CutGraph nf :=
  ⟨{ (selfEnergyCutLeft f).g with
      field := fun h => cond a ((selfEnergyCutLeft f).g.field h) ((selfEnergyCutLeft f).g.field h).dual },
    cond left (selfEnergyCutLeft f).side (selfEnergyCutRight f).side⟩

/-- **[R.15a.3.p3.s133]** The four graphs [R.15a.3.p3.s150]. -/
theorem seStruck_eq {nf : ℕ} (f : Fin nf) (left anti : Bool) : CtStruck.seStruck f left anti = seG f left (!anti) := by
  cases left <;> cases anti <;> rfl

/-- **[R.15a.3.p3.s134]** The chain of the four graphs, with its gluon line `6`–`9` (as [R.15a.3.p2.v60]). -/
theorem seG_chain {nf : ℕ} (f : Fin nf) (left a : Bool) :
    OneGluonChain (seG f left a) (0 : Fin 5) (6 : Fin 12) (cond a [0, 2, 4, 7, 10] [1, 11, 8, 5, 3] : List (Fin 12)) where
  line :=
    { inner := by
        refine eq_singleton_of_mem_iff (((List.nodup_finRange _).filter _).filter _) fun x => ?_
        refine (mem_innerGluonReps_iff x).trans ?_
        cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      tgt := by
        refine List.eq_nil_iff_forall_not_mem.2 fun x hx => ?_
        rw [mem_tgtGluonReps_iff] at hx
        revert hx
        cases a <;> fin_cases x <;> simp (config := {decide := true}) [FieldKind.dual]
      sym := by cases a <;> intro h <;> fin_cases h <;> simp [FieldKind.dual]
      fix := by intro h; fin_cases h <;> simp (config := {decide := true}) }
  target := by intro v; fin_cases v <;> simp (config := {decide := true})
  legs := by cases left <;> exact ⟨(0 : Fin 12), (1 : Fin 12), .refl _, rfl, rfl⟩
  start := by
    cases a
    · exact ⟨(1 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter, FieldKind.dual]⟩
    · exact ⟨(0 : Fin 12), by simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
  slots v := by
    refine ⟨?_, ?_, fun f' => slots_of_nodup ?_ f'⟩
    · fin_cases v <;> simp (config := {decide := true}) [isPdfOp]
    · fin_cases v <;> simp (config := {decide := true})
    · cases a <;> fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ, FieldKind.dual]
  colour σ h := by
    cases a <;> unfold pairColorFactor <;> fin_cases h <;> simp [FieldKind.dual] <;> split_ifs <;> simp_all [eq_comm]
  acyclic := by
    cases a <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  verts := by
    cases a <;> simp (config := {decide := true}) [ChainVerts, findField, hList, List.finRange_succ, List.filter,
      FieldKind.dual]
  sign := by
    cases a <;> simp (config := {decide := true}) [chainSg, vSg, findField, hList, List.finRange_succ, List.filter,
      FieldKind.dual]
  chain k R hk := by
    cases a <;> simp (config := {decide := true}) [openChain, hList, walkQuark, nextQuark, findField, List.finRange_succ,
      List.find?, List.filter, Term.base, hk, FieldKind.dual]

/-- **[R.15a.3.p3.s135]** `{0}` is the only region of the four graphs: a loop vertex in `A` would give two quark attachments
on one side. -/
theorem seG_region {nf : ℕ} (f : Fin nf) (left a : Bool) (R : Region (seG f left a)) : R.A = ({0} : Finset (Fin 5)) := by
  have h0 := R.2.target_mem (0 : Fin 5) rfl
  have h1 := R.2.current_not_mem (1 : Fin 5) f rfl
  have h2 := R.2.current_not_mem (2 : Fin 5) f rfl
  have s1 : (seG f left a).side (1 : Fin 5) = true := by cases left <;> rfl
  have s2 : (seG f left a).side (2 : Fin 5) = false := by cases left <;> rfl
  have h3 : (3 : Fin 5) ∉ R.1 := fun h3 => by
    have h := R.2.attach_one_quark true (0 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h0, h1, s1⟩) (5 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h3, h1, s1⟩)
      (by cases a <;> trivial) (by cases a <;> trivial)
    exact absurd (h : (0 : Fin 12) = 5) (show ¬ (0 : Fin 12) = 5 by decide)
  have h4 : (4 : Fin 5) ∉ R.1 := fun h4 => by
    have h := R.2.attach_one_quark false (1 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h0, h2, s2⟩) (7 : Fin 12)
      (by simp only [CutGraph.attachments, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨h4, h2, s2⟩)
      (by cases a <;> trivial) (by cases a <;> trivial)
    exact absurd (h : (1 : Fin 12) = 7) (show ¬ (1 : Fin 12) = 7 by decide)
  change R.1 = ({0} : Finset (Fin 5))
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨h0, fun v hv => ?_⟩
  fin_cases v
  exacts [rfl, absurd hv h1, absurd hv h2, absurd hv h3, absurd hv h4]

end DISFact
