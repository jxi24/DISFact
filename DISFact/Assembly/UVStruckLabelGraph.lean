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
        PairClass (fun a b => pairOnTargets hs [.quark a b] = true) T ρ t.unrelabel ∧
        (t.unrelabel.pairProj = [] ∨ t.unrelabel.pairProj = [.quark h0 h1]))
      ⟨⟨rfl, rfl, rfl⟩, PairClass.base _ T ρ _ R'.unrelabel _, .inl rfl⟩ ?_ ?_
    · rintro R t ⟨⟨k1, h2, h3⟩, h4, h5⟩ t' ht'
      obtain ⟨e1, -, e2, -, e3⟩ := approxTerm_support_fields R.A t t' ht'
      refine ⟨⟨e1.trans k1, e2.trans h2, e3.trans h3⟩, ?_⟩
      obtain ⟨R, rfl⟩ := (CutGraph.relabelIso Γ σV σH).regionIso.surjective R
      obtain rfl := hall R
      rw [unrelabel_of_mem_approxTerm (σV := σV) (σH := σH) G.aL G.aR (t := t) (t' := t') ht']
      have hov : t.unrelabel.pairProj = [.quark h0 h1] → overlapsPair (.quark h0 h1) t.unrelabel = true := fun h =>
        (overlapsPair_of_single _ h).trans (by simp [projEdges])
      refine ⟨h4.approx (Finset.mem_singleton_self T) G.hard G.onT (h5.imp_right hov), .inr ?_⟩
      exact h5.elim (fun h => addPair_of_nil _ h) fun h => (addPair_of_not_disjoint _ (hov h)).trans h
    · rintro t ⟨⟨h1, h2, h3⟩, h4, -⟩
      have hr : t.unrelabel.route = R'.unrelabel :=
        congrArg (fun R : MomentumRouting (Γ.relabel σV σH) => R.unrelabel) h1
      have hk : t.kin.pdf = none := by rw [h2]; rfl
      obtain ⟨t', e1, ⟨r', rfl⟩, e3⟩ := struckSE_unrelabel G.S G.gP G.zw G.cz G.cw G.cb t (hr ▸ B)
      exact termUVValueD_unrelabel_struck radialDimReg t G.reps G.noCt h3 hk (G.ons _) e1 e3
        fun u L lsq η d => preIntegrandD_withRes_unrelabel G.chain h4 hk r' ⟨Pi.single u 1, L, lsq, true⟩ rfl η d
  filter_upwards [hv] with ε hε
  rw [remainderUVValueD_eq_at radialDimReg th ct Tg _ i xB Q μr R' hR', key]
  exact (remainderUVValueDAt_eq_two radialDimReg ct Tg hall h₀ G.noCt G.ons i xB Q μr R'.unrelabel ε).trans hε

end DISFact
