import DISFact.Assembly.UVCancelAntiLeftInput
import DISFact.Assembly.UVVertexTreeValue

/-!
# [R.15a.3.p2.v185] on `antiVertexLeft` (B62 V9.5, V11)

The input of the UV value on `vertexLeftQ true f` at `ξ = 1`, from the mirror [R.15a.3.p2.v142c] on `vertexLeft f` with the
target `C T C` [R.15a.3.p2.v142b]: the loop integrals are those of the mirror [R.15a.3.p2.v151], the tree value
[R.15a.3.p2.v199] holds for every target, and the subtracted quark handbag of `C T C` is the subtracted antiquark handbag of
`T` [R.15a.3.p2.v153].
-/

namespace DISFact.CtGraphs

open Chain DISFact.GE MeasureTheory Filter
open scoped Topology

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v152]** The projected Born matrix [R.15a.3.p2j.h47] is fixed by `M ↦ C Mᵀ C` [R.15a.3.p2.v140]. -/
theorem cjM_handbagMat {nf : ℕ} (k : Kin nf) (d : ℂ) (v : LC) : cjM (handbagMat k d v) = handbagMat k d v := by
  simp only [handbagMat, photonChainMat, map_add, map_smul, cjM_slash, cjM_three]

/-- **[R.15a.3.p2.v152a]** Quark handbag sum with the target `C T C` against `M`: antiquark handbag sum with `T` against
`C Mᵀ C`. -/
theorem sum_handbagAmp_cj {nf : ℕ} (k : Kin nf) (f : Fin nf) (m0 m1 : LC) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ x : Fin 3 × Fin 4 × Fin 4, handbagAmp { k with T := cjTarget k.T } f m0 m1 x * M x.2.2 x.2.1 =
      ∑ x : Fin 3 × Fin 4 × Fin 4, antiHandbagAmp k f m0 m1 x * cjM M x.2.1 x.2.2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  exact (sum_mul_cjM (fun a b => antiHandbagAmp k f m0 m1 (c, a, b)) M).symm

/-- **[R.15a.3.p2.v152b]** The bare Born integrands agree. -/
theorem ctCurrentVal_cj {nf : ℕ} (k : Kin nf) (f : Fin nf) (d : ℂ) (p : LF.Momentum) :
    ctCurrentVal { k with T := cjTarget k.T } f d p = antiCtCurrentVal k f d p := by
  have h := sum_handbagAmp_cj k f (legMom k.q p) (legMom k.q p) (((k.charge f : ℂ) ^ 2) • handbagMat k d (LF.onShell p))
  rw [map_smul, cjM_handbagMat] at h
  exact congrArg ((LF.cutFactor p.1 : ℂ) * ·) h

/-- **[R.15a.3.p2.v152c]** The tree quark density of `C T C` is the tree antiquark density of `T`. -/
theorem treeQuarkDensity_cj {nf : ℕ} (T : TargetSubgraph nf) (f : Fin nf) :
    (cjTarget T).treeQuarkDensity f = T.treeAntiquarkDensity f := by
  funext m
  have hγ : cjM ((1 / 2 : ℂ) • gammaPlus) = (1 / 2 : ℂ) • gammaPlus := by
    rw [← gamma_cvec_n_eq_gammaPlus, map_smul, cjM_slash]
  simp only [TargetSubgraph.treeQuarkDensity, TargetSubgraph.treeAntiquarkDensity]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := sum_mul_cjM (fun a b => T.amp [(.antiquark f, true), (.quark f, false)] ![m, m]
    (Fin.cons a (Fin.cons b finZeroElim)) (Fin.cons c (Fin.cons c finZeroElim))) ((1 / 2 : ℂ) • gammaPlus)
  rw [hγ] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- **[R.15a.3.p2.v153] The Born-level identity:** the subtracted quark handbag with the target `C T C` is the subtracted
antiquark handbag with `T`, for every `ε`. -/
theorem bornSub1_cj (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) (ε : ℂ) : bornSub1 ct (cjTarget T) true f i x Q μr ε = bornSub1 ct T false f i x Q μr ε := by
  have h := evalD_handbag_eq radialDimReg ct (cjTarget T) f i x Q μr ε
  have h' := evalD_antiHandbagB_eq radialDimReg ct T f i x Q μr ε
  simp only [bornSub1]
  rw [h.1, h.2, h'.1, h'.2, treeQuarkDensity_cj]
  refine congrArg₂ _ (congrArg _ (integral_congr_ae (ae_of_all _ fun p => ?_))) rfl
  exact ctCurrentVal_cj (disKin th ct T i x Q μr) f (4 - 2 * ε) p

/-- **[R.15a.3.p2.v153a]** The residues [R.15a.3.p2.v184] agree. -/
theorem vtxResidue_cj (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (f : Fin th.nf) (i : StructFn)
    (x Q μr : ℝ) : vtxResidue ct (cjTarget T) true f i x Q μr = vtxResidue ct T false f i x Q μr := by
  rw [vtxResidue, vtxResidue, bornSub1_cj]

/-- **[R.15a.3.p2.v154]** [R.15a.3.p2.v199] for any list of UV subtractions: the tree does not read it. -/
theorem vertexLeftTreeValue_uvSub (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (f : Fin th.nf) (R : MomentumRouting (vertexLeft f)) {o u : Fin (vertexLeft f).g.loops}
    (hC : Centre (vertexLeftQFrame false f) R 1 o u) (hq7 : R.qCoeff 7 = 1) (l : List (UVSub (vertexLeft f)))
    {b : Term (vertexLeft f)} (hb : b = { Term.base (disKin th ct T i x Q μr) R with uvSub := l }) :
    vertexLeftC f b * ((∫ z : {k // k ≠ u} → LF.Momentum, vertexLeftTree f b o u (withHard u z 0 0)) -
      ∫ z : {k // k ≠ u} → LF.Momentum, vertexLeftTreeHard f (vertexLeftT0 f b) o u (withHard u z 0 0)) =
        vtxResidue ct T true f i x Q μr := by
  subst hb
  set b : Term (vertexLeft f) := { Term.base (disKin th ct T i x Q μr) R with uvSub := l }
  obtain ⟨r1, r2, r3, r4, r5⟩ := vertexLeftT0_facts f (disKin th ct T i x Q μr) R l
  have hl7 : ∀ L, ((vertexLeftT0 f b).factorTerm.lsub 7).apply L o =
      ⟨(L o).plus, 0 * (L o).minus, (0 : ℝ) • (L o).perp⟩ := fun L =>
    (vertexLeft_target_lsub f b (fun _ => rfl) hC 7 (by simp) L).1
  have hs : (R.loopCoeff 7 o : ℝ) = 1 ∨ (R.loopCoeff 7 o : ℝ) = -1 := by
    have : R.loopCoeff 7 o = 1 ∨ R.loopCoeff 7 o = -1 := hC.co
    rcases this with h | h <;> simp [h]
  refine treeValue_of_forms ct T true f i x Q μr rfl (⟨o, hC.ne⟩ : {k // k ≠ u})
    (fun i => Subtype.ext ((hC.all i.1).resolve_right i.2)) hs (vertexLeftC_eq f b) (fun z => ?_) fun z => ?_
  · have h := vertexLeftTree_eq f b rfl rfl rfl rfl hC hq7 (withHard u z 0 0) rfl
    rw [withHard_other hC.ne] at h
    exact h
  · have h := vertexLeftTreeHard_density f (vertexLeftT0 f b) r4 r5 (r1.symm ▸ hC) (r1.symm ▸ hq7) hl7
      (withHard u z 0 0) rfl r3
    rw [withHard_other hC.ne, r2] at h
    exact h

/-- **[R.15a.3.p2.v155]** The mirror [R.15a.3.p2.v142c] of the bare term is the bare term with target `C T C`. -/
theorem antiMirror_base (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) (i : StructFn) (x Q μr : ℝ)
    (f : Fin th.nf) (R : MomentumRouting (vertexLeftQ true f)) (l : List (UVSub (vertexLeftQ true f))) :
    antiMirror f { Term.base (disKin th ct T i x Q μr) R with uvSub := l } =
      { Term.base (disKin th ct (cjTarget T) i x Q μr) (routingOfFieldMap (vertexLeft f) _ R) with uvSub := [] } :=
  term_eq_of_fields rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- **[R.15a.3.p2.v156]** Routing facts [R.15a.3.p2.v113k] on `antiVertexLeft`. -/
theorem antiVertexLeft_routing_facts {nf : ℕ} (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexLeftQ true f).g.nV)} {σH : Equiv.Perm (Fin (vertexLeftQ true f).g.nH)}
    {R' : MomentumRouting ((vertexLeftQ true f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexLeftQ true f).relabel σV σH)
      ((vertexLeftQ true f).relabel σV σH).regionUnion = some R') :
    (∃ o u, Centre (vertexLeftQFrame true f) R'.unrelabel 1 o u) ∧
      R'.unrelabel.qCoeff 2 = 0 ∧ R'.unrelabel.qCoeff 4 = 0 ∧
      R'.unrelabel.qCoeff 5 = R'.unrelabel.qCoeff 7 ∧ R'.unrelabel.qCoeff 7 = 1 := by
  refine ⟨vertexLeftQ_centre_one true f hR,
    vertexLeft_qCoeff_of_avoids f (routingOfFieldMap (vertexLeft f) _ R'.unrelabel) fun h hh => ?_⟩
  refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH h) ?_
  have h1 : (vertexLeftQ true f).g.vtx h ∈ (vertexLeftQ true f).regionUnion :=
    CutGraph.A_subset_regionUnion (Γ := vertexLeftQ true f) (vertexLeftQR₁ true f) hh
  rw [relabel_vtx]
  exact (mem_regionUnion_relabel _).mpr h1

/-- **[R.15a.3.p2.v157] The loop input on `antiVertexLeft`** ([R.15a.3.p2.v176] with [R.15a.3.p2.v151]): `c`, `B`, `B₀` are
those of the mirror. -/
theorem antiVertexLeft_loopInput (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ)
    {R : MomentumRouting (vertexLeftQ true f)} {o u : Fin (vertexLeftQ true f).g.loops}
    (hC : Centre (vertexLeftQFrame true f) R 1 o u)
    (hq : R.qCoeff 2 = 0 ∧ R.qCoeff 4 = 0 ∧ R.qCoeff 5 = R.qCoeff 7 ∧ R.qCoeff 7 = 1) {b : Term (vertexLeftQ true f)}
    (hb : b = { Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R }) :
    LoopInput (vtxTerms (Γ := vertexLeftQ true f) {0} {0, 3} (.quark 0 1) (.quark 2 1) b) u
      (vertexLeftC f (antiMirror f b)) (fun z => vertexLeftTree f (antiMirror f b) o u (withHard u z 0 0))
      (fun z => vertexLeftTreeHard f (vertexLeftT0 f (antiMirror f b)) o u (withHard u z 0 0)) := by
  have hr : b.route = R := by rw [hb]; rfl
  have hC' : Centre (vertexLeftQFrame true f) b.route 1 o u := by rw [hr]; exact hC
  have hM := centre_antiMirror hC'
  obtain ⟨q2, q4, q5, q7⟩ : b.route.qCoeff 2 = 0 ∧ b.route.qCoeff 4 = 0 ∧ b.route.qCoeff 5 = b.route.qCoeff 7 ∧
      b.route.qCoeff 7 = 1 := by rw [hr]; exact hq
  have hk : ∀ k : Kin th.nf, k.x = x → k.Q = Q → k.q.plus ≠ 0 ∧ k.q.minus ≠ 0 := fun k h1 h2 => by
    have h := (kin_q_plus_ne k (by rw [h1]; exact hx0) (by rw [h1]; exact hx1)).1
    exact ⟨h, kin_q_minus_ne k h (by rw [h2]; exact hQ)⟩
  have k0 := hk (antiMirror f b).factorTerm.kin (by rw [hb]; rfl) (by rw [hb]; rfl)
  have k1 := hk (vertexLeftT1 f (antiMirror f b)).factorTerm.kin (by rw [hb]; rfl) (by rw [hb]; rfl)
  have a0 := ae_vertexLeftOuter f (antiMirror f b) hM q7 k0.1 k0.2
  have a1 := ae_vertexLeftOuter f (vertexLeftT1 f (antiMirror f b)) hM q7 k1.1 k1.2
  have hp : b.pairProj = [] := by rw [hb]; rfl
  have hpdf : b.kin.pdf = none := by rw [hb]; rfl
  have hins : ∀ h, b.ins h = 1 := by rw [hb]; exact fun _ => rfl
  have hres : ∀ e, b.res e = none := by rw [hb]; exact fun _ => rfl
  have h4 : b.gnum 4 = .feynman := by rw [hb]; simp [Term.base]
  have h9 : b.gnum 9 = .feynman := by rw [hb]; simp [Term.base]
  have hξ' : b.kin.gaugeParam = 1 := by rw [hb]; exact hξ
  have hv : b.vsub 0 = MomSub.id _ := by rw [hb]; rfl
  have hv4 : b.vsub 4 = MomSub.id _ := by rw [hb]; rfl
  have hl : ∀ h, b.lsub h = MomSub.id _ := by rw [hb]; exact fun _ => rfl
  have hh : b.hardPlus = none := by rw [hb]; rfl
  have ho : ∀ z : {k // k ≠ u} → LF.Momentum, withHard u z 0 0 o = z ⟨o, hC.ne⟩ := fun z => by simp [withHard, hC.ne]
  clear hb
  have e1 : ∀ c B : ℂ, -(c * B) = vtxCoeff 1 * c * B := fun c B => by simp only [vtxCoeff]; ring
  have e2 : ∀ c B : ℂ, 2 * (c * B) = vtxCoeff 2 * c * B := fun c B => by simp only [vtxCoeff]; ring
  have key := fun z : {k // k ≠ u} → LF.Momentum =>
    antiVertexLeft_integral_uvLogCoeff f b hp hpdf hins hres h4 h9 hξ' hv hl hv4 hh hC' q2 q4 q5 (withHard u z 0 0) 0
  refine ⟨?_, fun j hj => ?_⟩
  · filter_upwards [ae_outer ⟨o, hC.ne⟩ a0] with z hz
    refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    exact (key z).1 (by rw [ho]; exact hz)
  · filter_upwards [ae_outer ⟨o, hC.ne⟩ a1] with z hz
    refine (integral_congr_ae (ae_of_all _ fun l => congrArg (fun ℓ => uvLogCoeff (uvBarInput _ u ℓ 0))
      (withHard_eq_update u z l 0))).trans ?_
    have r := (key z).2 (by rw [ho]; exact hz)
    fin_cases j
    · exact absurd rfl hj
    · exact r.1.trans (e1 _ _)
    · exact r.2.1.trans (e2 _ _)
    · refine r.2.2.trans ?_
      simp [vtxCoeff]

/-- **[R.15a.3.p2.v158] The input on `antiVertexLeft`** [R.15a.3.p2.v185] at `ξ = 1`, without a hypothesis on the graph. -/
theorem vertexInput_antiVertexLeft (hξ : th.gaugeParam = 1) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    (f : Fin th.nf) (i : StructFn) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) {Q : ℝ} (hQ : Q ≠ 0) (μr : ℝ) :
    VertexInput ct T i x Q μr f 1 := by
  rintro R ⟨σV, σH, R', hR', rfl⟩
  have hI := vertexLeftQ_isDIS true f
  obtain ⟨hcan, -⟩ := canonical_of_routing_relabel hI.1.wf (Nat.succ_pos 4) (vertexQ_qSource true f).1
    (Canon.hasCutWilson_eq_false_of_isDIS hI.1.toIsDISBase) (vertexLeftQ_seenQ true f σV σH) hR'
  obtain ⟨⟨o, u, hC⟩, hq⟩ := antiVertexLeft_routing_facts f hcan
  refine ⟨u, _, _, _, vertexLeftQ_uvSubsOf true f hC, antiVertexLeft_loopInput hξ ct T f i hx0 hx1 hQ μr hC hq rfl, ?_⟩
  exact (vertexLeftTreeValue_uvSub ct (cjTarget T) i x Q μr f _ (centre_antiMirror
    (t := { Term.base (disKin th ct T i x Q μr) R'.unrelabel with uvSub := uvSubsOf R'.unrelabel }) hC) hq.2.2.2 []
    (antiMirror_base ct T i x Q μr f R'.unrelabel _)).trans (vtxResidue_cj ct T f i x Q μr)

end DISFact.CtGraphs
