import DISFact.Assembly.LowOrderChainD4

/-!
# The Dirac body along the open chains ([R.15c.1] tree branch, step (2))

The Dirac/Lorentz body [R.15c.1.h142] of a low-order DIS term regrouped along the open chains
[GE.E24n] ([R.15c.1.h239], [R.15c.1.h241]), and the several-chain form of the fibre sum
[R.15c.1.h179]: a product of path products [R.15c.1.h169] with disjoint junctions contracts to
the product of the chain-matrix entries.
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **[R.15c.1.h244] Data of one chain** for a path product [R.15c.1.h169]: the matrices in
product order, the junction labels and the two end labels. -/
structure PathData (ι : Type*) where
  /-- **[R.15c.1.h244]** The matrices `M₁ … M_m` in product order. -/
  Ms : List (Matrix (Fin 4) (Fin 4) ℂ)
  /-- **[R.15c.1.h244]** The junction labels `c₁ … c_{m−1}`. -/
  cs : List ι
  /-- **[R.15c.1.h244]** The left end label. -/
  a : Fin 4
  /-- **[R.15c.1.h244]** The right end label. -/
  b : Fin 4

/-- **[R.15c.1.h244] Contraction along one chain beside a spectator factor:** summing the
junction labels of a path product [R.15c.1.h169] times a factor `K` that does not read them
gives the entry `[a, b]` of `M₁ ⋯ M_m` times the sum of `K` over the remaining free labels. -/
theorem sum_freeSet_pathProd_mul (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∀ (cs : List ι) (F : Finset ι) (s0 : ι → Fin 4) (a b : Fin 4) (K : (ι → Fin 4) → ℂ),
      cs.Nodup → cs.length + 1 = Ms.length → (∀ c ∈ cs, c ∉ F) →
      (∀ c ∈ cs, ∀ s x, K (Function.update s c x) = K s) →
      ∑ s ∈ freeSet s0 (cs.toFinset ∪ F), pathProd s Ms cs a b * K s =
        Ms.prod a b * ∑ s ∈ freeSet s0 F, K s := by
  induction Ms with
  | nil => intro cs F s0 a b K _ hl; simp at hl
  | cons M Ms ih =>
    intro cs F s0 a b K hnd hl hF hK
    cases cs with
    | nil =>
      cases Ms with
      | nil =>
        rw [List.toFinset_nil, Finset.empty_union, List.prod_singleton, Finset.mul_sum]
        rfl
      | cons _ _ => simp at hl
    | cons c cs =>
      rw [List.nodup_cons] at hnd
      have hcF : c ∉ cs.toFinset ∪ F := by
        simp only [Finset.mem_union, List.mem_toFinset, not_or]
        exact ⟨hnd.1, hF c (List.mem_cons_self ..)⟩
      rw [sum_freeSet_erase s0 (F := (c :: cs).toFinset ∪ F) (e := c) (by simp),
        List.toFinset_cons, Finset.insert_union, Finset.erase_insert hcF]
      have hstep : ∀ s, ∑ x : Fin 4, pathProd (Function.update s c x) (M :: Ms) (c :: cs) a b *
            K (Function.update s c x) =
          ∑ x : Fin 4, M a x * (pathProd s Ms cs x b * K s) := by
        intro s
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pathProd_cons_cons, Function.update_self, pathProd_update s c x Ms cs x b hnd.1,
          hK c (List.mem_cons_self ..) s x, mul_assoc]
      rw [Finset.sum_congr rfl fun s _ => hstep s, Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [List.prod_cons, Matrix.mul_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih cs F s0 x b K hnd.2 (by simpa using hl)
        (fun c' hc' => hF c' (List.mem_cons_of_mem _ hc'))
        (fun c' hc' => hK c' (List.mem_cons_of_mem _ hc')), mul_assoc]

/-- **[R.15c.1.h245] Several chains beside a spectator factor:** with pairwise disjoint
junctions, summing all junction labels of a product of path products [R.15c.1.h169] times a
factor `K` that does not read them gives the product of the chain entries times the sum of `K`. -/
theorem sum_freeSet_prod_pathProd_mul :
    ∀ (chs : List (PathData ι)) (F : Finset ι) (s0 : ι → Fin 4) (K : (ι → Fin 4) → ℂ),
      (chs.flatMap PathData.cs).Nodup → (∀ p ∈ chs, p.cs.length + 1 = p.Ms.length) →
      (∀ c ∈ chs.flatMap PathData.cs, c ∉ F) →
      (∀ c ∈ chs.flatMap PathData.cs, ∀ s x, K (Function.update s c x) = K s) →
      ∑ s ∈ freeSet s0 ((chs.flatMap PathData.cs).toFinset ∪ F),
          (chs.map fun p => pathProd s p.Ms p.cs p.a p.b).prod * K s =
        (chs.map fun p => p.Ms.prod p.a p.b).prod * ∑ s ∈ freeSet s0 F, K s
  | [], F, s0, K, _, _, _, _ => by simp
  | p :: chs, F, s0, K, hnd, hl, hF, hK => by
    rw [List.flatMap_cons] at hnd hF hK
    have hdis := List.disjoint_of_nodup_append hnd
    have hK' : ∀ c ∈ p.cs, ∀ s x,
        (chs.map fun q => pathProd (Function.update s c x) q.Ms q.cs q.a q.b).prod *
            K (Function.update s c x) =
          (chs.map fun q => pathProd s q.Ms q.cs q.a q.b).prod * K s := by
      intro c hc s x
      rw [hK c (List.mem_append_left _ hc) s x]
      congr 2
      exact List.map_congr_left fun q hq => pathProd_update s c x q.Ms q.cs q.a q.b
        fun hcq => hdis hc (List.mem_flatMap.2 ⟨q, hq, hcq⟩)
    rw [List.flatMap_cons, List.toFinset_append, Finset.union_assoc]
    simp only [List.map_cons, List.prod_cons, mul_assoc]
    rw [sum_freeSet_pathProd_mul p.Ms p.cs _ s0 p.a p.b _ hnd.of_append_left
      (hl p (List.mem_cons_self ..)) ?_ hK',
      sum_freeSet_prod_pathProd_mul chs F s0 K hnd.of_append_right
        (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        (fun c hc => hF c (List.mem_append_right _ hc))
        (fun c hc => hK c (List.mem_append_right _ hc))]
    intro c hc
    simp only [Finset.mem_union, List.mem_toFinset, not_or]
    exact ⟨hdis hc, hF c (List.mem_append_left _ hc)⟩

/-- **[R.15c.1.h245]** `δ`-labels alone sum to `1`. -/
theorem sum_freeSet_deltas (μ : ι → Fin 4) (gl : List ι) (s0 : ι → Fin 4) (hnd : gl.Nodup) :
    ∑ s ∈ freeSet s0 gl.toFinset, (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod =
      1 := by
  have h := sum_freeSet_deltas_pathProd_eq_prod μ [] gl [(1 : Matrix (Fin 4) (Fin 4) ℂ)] 0 0 s0
    (by simpa using hnd) rfl
  rw [List.append_nil] at h
  have h1 : ∀ s : ι → Fin 4, pathProd s [(1 : Matrix (Fin 4) (Fin 4) ℂ)] ([] : List ι) 0 0 = 1 :=
    fun s => by
      show (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 0 = 1
      simp
  simpa [h1] using h

/-- **[R.15c.1.h245] `δ`-labels and several chains:** with free labels `gl ++ (junctions)`
(distinct), the sum of `∏_{g ∈ gl} δ(s g, μ g)` times the product of the path products is the
product of the chain entries `(M₁ ⋯ M_m)[a, b]`. -/
theorem sum_freeSet_deltas_prod_pathProd (μ : ι → Fin 4) (gl : List ι) (chs : List (PathData ι))
    (s0 : ι → Fin 4) (hnd : (gl ++ chs.flatMap PathData.cs).Nodup)
    (hl : ∀ p ∈ chs, p.cs.length + 1 = p.Ms.length) :
    ∑ s ∈ freeSet s0 (gl ++ chs.flatMap PathData.cs).toFinset,
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod *
          (chs.map fun p => pathProd s p.Ms p.cs p.a p.b).prod =
      (chs.map fun p => p.Ms.prod p.a p.b).prod := by
  have hdis := List.disjoint_of_nodup_append hnd
  rw [List.toFinset_append, Finset.union_comm]
  simp only [mul_comm (List.prod (List.map (fun g => _) gl))]
  rw [sum_freeSet_prod_pathProd_mul chs gl.toFinset s0 _ hnd.of_append_right hl
    (fun c hc hcg => hdis (List.mem_toFinset.1 hcg) hc) ?_,
    sum_freeSet_deltas μ gl s0 hnd.of_append_left, mul_one]
  intro c hc s x
  congr 1
  refine List.map_congr_left fun g hg => ?_
  have hne : g ≠ c := fun h => hdis hg (h ▸ hc)
  rw [Function.update_of_ne hne]

end Abstract

/-- **[R.15c.1.h246] Graph side of the Dirac identity, several chains:** if the free half-edges
[R.15c.1.h166] are the `δ`-labels `gl` and the junctions of the chains `chs`, and at every lifted
spin function the Dirac body [R.15c.1.h142] is `∏_{g ∈ gl} δ(s g, μ g)` times the product of the
path products of the chains, then the fibre sum of the Dirac bodies is the product of the chain
entries (several-chain form of [R.15c.1.h179]). -/
theorem fibreSum_diracBody_eq_prodChains (t : Term Γ) (σ : Assign Γ) (hσ : tgtSpinOnly σ)
    (L : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) (gl : List (Fin Γ.g.nH))
    (μ : Fin Γ.g.nH → Fin 4) (chs : List (PathData (Fin Γ.g.nH)))
    (hfree : freeHE (Γ := Γ) = (gl ++ chs.flatMap PathData.cs).toFinset)
    (hnd : (gl ++ chs.flatMap PathData.cs).Nodup)
    (hl : ∀ p ∈ chs, p.cs.length + 1 = p.Ms.length)
    (hBody : ∀ s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)),
      diracBody t (liftSpin σ s) L η ρL ρR =
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod *
          (chs.map fun p => pathProd s p.Ms p.cs p.a p.b).prod) :
    ∑ σ' ∈ Finset.univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBody t σ' L η ρL ρR =
      (chs.map fun p => p.Ms.prod p.a p.b).prod := by
  refine ((sum_fibre_eq_sum_freeSet σ hσ (fun σ' => diracBody t σ' L η ρL ρR)
    (fun s => diracBody t (liftSpin σ s) L η ρL ρR) fun σ' hp =>
      (congrArg (fun x => diracBody t x L η ρL ρR) (liftSpin_spinOf hp)).symm).trans
    (Finset.sum_congr rfl hBody)).trans ?_
  rw [hfree]
  exact sum_freeSet_deltas_prod_pathProd μ gl chs _ hnd hl

/-- **[R.15c.1.h242]** The half-edges of the open chains [GE.E24n] carry quark field. -/
theorem openChains_flatten_quark {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) {q : Fin Γ.g.nH} (hq : q ∈ hss.flatten) :
    ∃ f, Γ.g.field q = .quark f := by
  obtain ⟨hs, hm, hqs⟩ := List.mem_flatten.mp hq
  obtain ⟨h0, rfl, -, hf0⟩ := openChains_head_quark h hm
  rcases List.mem_cons.mp hqs with rfl | hqs
  · exact hf0
  · obtain ⟨p, -, hp⟩ := walkQuark_exists_pred _ hqs
    exact nextQuark_field hp

/-- **[R.15c.1.h243] The Dirac body along the open chains:** at low order off the photon bubble
the Dirac body [R.15c.1.h142] is the product of the Dirac vertex parts along the chain tails
(the target vertex gives `1`, [R.15c.1.h137]), the quark line matrices along the chains (each
read at its outgoing quark half-edge, with its colour `δ`, [R.15c.1.h218]) and the gluon line
factors ([R.15c.1.h239], [R.15c.1.h241]). -/
theorem diracBody_openChains (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (hbub : ¬ Γ.g.PhotonBubble)
    {t : Term Γ} {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    diracBody t σ ℓ η ρL ρR =
      ((hss.flatMap List.tail).map fun q => vertexDirac t σ ℓ ρL ρR (Γ.g.vtx q)).prod *
        ((hss.flatten.map fun q => quarkLineMat t ℓ η q (spinOf σ (Γ.g.pair q)) (spinOf σ q) *
            lineColor σ (min q (Γ.g.pair q))).prod *
          ∏ x ∈ Finset.univ.filter (fun x : Fin Γ.g.nH => x < Γ.g.pair x ∧
            Γ.g.field x = .gluon), lineFactor t σ ℓ η x) := by
  obtain ⟨vT, hT⟩ := hD.exists_target
  have hvT : Γ.g.kind vT = .target := (hT vT).mpr rfl
  have h1 : vertexDirac t σ ℓ ρL ρR vT = 1 := by simp [vertexDirac, hvT]
  have hl : (hss.flatten.map fun q => lineFactor t σ ℓ η (min q (Γ.g.pair q))) =
      hss.flatten.map fun q => quarkLineMat t ℓ η q (spinOf σ (Γ.g.pair q)) (spinOf σ q) *
        lineColor σ (min q (Γ.g.pair q)) := by
    refine List.map_congr_left fun q hq => ?_
    obtain ⟨f, hf⟩ := openChains_flatten_quark h hq
    exact lineFactor_quark_of_pair hD t σ ℓ η hf (min_choice q (Γ.g.pair q))
  unfold diracBody
  rw [prod_vertices_openChains hD hk h hvT, prod_lines_openChains hD hk hbub h, h1, one_mul, hl]

/-- **[R.15c.1.h247]** The unique quark and antiquark slots at a non-target low-order vertex
[R.15c.1.h192], with the flavour of the vertex kind. -/
theorem lowOrder_quark_slots_kind (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {v : Fin Γ.g.nV} (hv : Γ.g.kind v ≠ .target) :
    ∃ (f : Fin nf) (q a : Fin Γ.g.nH), (Γ.g.kind v = .current f ∨ Γ.g.kind v = .qqg f) ∧
      Γ.g.vtx q = v ∧ Γ.g.vtx a = v ∧
      Γ.g.field q = .quark f ∧ Γ.g.field a = .antiquark f ∧
      ∀ h, Γ.g.vtx h = v → (Γ.g.field h).quarkLike → h = q ∨ h = a := by
  classical
  obtain ⟨f, hc | hc⟩ := lowOrder_nonTarget_kind hD hk hv
  all_goals
    have hs := hD.wf.signature v _ (by rw [hc]; rfl)
    rcases hs with hs | ⟨b, h, _⟩
    · have hq : FieldKind.quark f ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by rw [hs]; simp
      have ha : FieldKind.antiquark f ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by rw [hs]; simp
      obtain ⟨q, hqv, hq⟩ := Multiset.mem_map.mp hq
      obtain ⟨a, hav, ha⟩ := Multiset.mem_map.mp ha
      have hinj := Multiset.inj_on_of_nodup_map (f := Γ.g.field)
        (s := (Γ.g.halfEdgesAt v).val) (by rw [hs]; simp)
      refine ⟨f, q, a, by simp [hc], by simpa [FGraph.halfEdgesAt] using hqv,
        by simpa [FGraph.halfEdgesAt] using hav, hq, ha, fun h hh hlike => ?_⟩
      have hm : h ∈ (Γ.g.halfEdgesAt v).val := by simp [FGraph.halfEdgesAt, hh]
      have hf := Multiset.mem_map_of_mem Γ.g.field hm
      rw [hs] at hf
      rcases (show Γ.g.field h = .quark f ∨ Γ.g.field h = .antiquark f by
        cases he : Γ.g.field h <;> simp_all [FieldKind.quarkLike]) with he | he
      · exact Or.inl (hinj h hm q hqv (he.trans hq.symm))
      · exact Or.inr (hinj h hm a hav (he.trans ha.symm))
    · exact (hD.no_pdfOp _ _ h).elim

/-- **[R.15c.1.h247]** The first half-edge of a species at a vertex, when it is the only one. -/
theorem findField_zero_of_unique {v : Fin Γ.g.nV} {f : FieldKind nf} {h : Fin Γ.g.nH}
    (hv : Γ.g.vtx h = v) (hf : Γ.g.field h = f)
    (hu : ∀ h', Γ.g.vtx h' = v → Γ.g.field h' = f → h' = h) : findField Γ v f 0 = some h := by
  unfold findField
  have hm : h ∈ (hList Γ v).filter (fun h => Γ.g.field h = f) := by
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨hv, hf⟩
  generalize hl : (hList Γ v).filter (fun h => Γ.g.field h = f) = l at hm ⊢
  cases l with
  | nil => simp at hm
  | cons x xs =>
    have hx : x ∈ (hList Γ v).filter (fun h => Γ.g.field h = f) := hl ▸ List.mem_cons_self ..
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx
    rw [hu x hx.1 hx.2]
    rfl

/-- **[R.15c.1.h248] Dirac matrix of a chain vertex** (helper): at a `current f` vertex
`c γ(e_ρ)` (`ρ` the photon label of its side of the cut), at a `qqg f` vertex `c γ(e_μ)` (`μ` the
spin label of its gluon half-edge under `σ`), with the constants of [R.15c.1.h164] and
[R.15c.1.h165]; `0` otherwise. -/
noncomputable def chainVtxMat (t : Term Γ) (σ : Assign Γ) (ρL ρR : Fin 4) (v : Fin Γ.g.nV) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  match Γ.g.kind v with
  | .current f => Chain.sideConj (Γ.side v) (Complex.I * 1 * (t.kin.charge f : ℂ)) •
      DiracModel4.γ (Chain.basisSlot (if Γ.side v then ρL else ρR))
  | .qqg _ => match findField Γ v .gluon 0 with
    | some hg => Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) •
        DiracModel4.γ (Chain.basisSlot (spinOf σ hg))
    | none => 0
  | _ => 0

/-- **[R.15c.1.h248] Dirac part of a chain vertex:** at low order, the vertex reached by a walk
step `p → q` has Dirac part [R.15c.1.h137] the entry `[s q, s (pair p)]` of its chain-vertex
matrix (outgoing quark `q`, incoming antiquark `pair p`). Premise `hgl`: a `qqg` vertex has its
gluon slot (to be discharged from the vertex signature). -/
theorem vertexDirac_chain_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    {p q : Fin Γ.g.nH} (hpq : nextQuark p = some q)
    (hgl : ∀ f, Γ.g.kind (Γ.g.vtx q) = .qqg f → ∃ hg, findField Γ (Γ.g.vtx q) .gluon 0 = some hg)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4) :
    vertexDirac t σ ℓ ρL ρR (Γ.g.vtx q) =
      chainVtxMat t σ ρL ρR (Γ.g.vtx q) (spinOf σ q) (spinOf σ (Γ.g.pair p)) := by
  obtain ⟨hvq, g, hpf⟩ := nextQuark_spec' p q hpq
  have hvt := (nextQuark_inj_lowOrder hD hk hpq hpq).2
  obtain ⟨f, qq, a, hc, hqv, hav, hqf, haf, hu⟩ := lowOrder_quark_slots_kind hD hk hvt
  obtain ⟨g', hqg⟩ := nextQuark_field hpq
  have hqq : q = qq := by
    rcases hu q rfl (by simp [hqg, FieldKind.quarkLike]) with h | h
    · exact h
    · rw [h, haf] at hqg; cases hqg
  have hpa : Γ.g.pair p = a := by
    have hpf' : Γ.g.field (Γ.g.pair p) = .antiquark g := by rw [hD.wf.dual, hpf]; rfl
    rcases hu (Γ.g.pair p) hvq.symm (by simp [hpf', FieldKind.quarkLike]) with h | h
    · rw [h, hqf] at hpf'; cases hpf'
    · exact h
  subst hqq hpa
  have hQ : findField Γ (Γ.g.vtx q) (.quark f) 0 = some q :=
    findField_zero_of_unique rfl hqf fun h' hv' hf' => by
      rcases hu h' hv' (by simp [hf', FieldKind.quarkLike]) with h | h
      · exact h
      · rw [h, haf] at hf'; cases hf'
  have hA : findField Γ (Γ.g.vtx q) (.antiquark f) 0 = some (Γ.g.pair p) :=
    findField_zero_of_unique hav haf fun h' hv' hf' => by
      rcases hu h' hv' (by simp [hf', FieldKind.quarkLike]) with h | h
      · rw [h, hqf] at hf'; cases hf'
      · exact h
  rcases hc with hc | hc
  · rw [vertexDirac_current t σ ℓ ρL ρR hc (hOut := q) (hIn := Γ.g.pair p)
      (by simp [slotHE, slotField, hQ])
      (by simp [slotHE, slotField, hA])]
    simp only [chainVtxMat, hc, spinOf]
  · obtain ⟨hg', hg⟩ := hgl f hc
    rw [vertexDirac_qqg t σ ℓ ρL ρR hc (hOut := q) (hIn := Γ.g.pair p)
      (by simp [slotHE, slotField, hQ])
      (by simp [slotHE, slotField, hA]) (hg := hg') (by simp [slotHE, slotField, hg])]
    simp only [chainVtxMat, hc, hg, spinOf]

/-- **[R.15c.1.h249]** The single gluon slot of a quark-gluon vertex is selected by
`findField`, as required by [R.15c.1.h248]. -/
theorem findField_gluon_of_qqg (hD : Γ.IsDIS) {v : Fin Γ.g.nV} {f : Fin nf}
    (hv : Γ.g.kind v = .qqg f) :
    ∃ g, Γ.g.vtx g = v ∧ Γ.g.field g = .gluon ∧ findField Γ v .gluon 0 = some g := by
  rcases hD.wf.signature v _ (by rw [hv]; rfl) with hs | ⟨a, ha, _⟩
  · have hm : FieldKind.gluon ∈ (Γ.g.halfEdgesAt v).val.map Γ.g.field := by rw [hs]; simp
    obtain ⟨g, hgm, hgf⟩ := Multiset.mem_map.mp hm
    have hgv : Γ.g.vtx g = v := by simpa [FGraph.halfEdgesAt] using hgm
    have hinj := Multiset.inj_on_of_nodup_map (f := Γ.g.field)
      (s := (Γ.g.halfEdgesAt v).val) (by rw [hs]; simp)
    exact ⟨g, hgv, hgf, findField_zero_of_unique hgv hgf fun j hj hjf =>
      hinj j (by simp [FGraph.halfEdgesAt, hj]) g hgm (hjf.trans hgf.symm)⟩
  · exact (hD.no_pdfOp _ a ha).elim

/-- **[R.15c.1.h249]** The Dirac part of a low-order chain vertex, with the gluon-slot
premise of [R.15c.1.h248] discharged by well-formedness. -/
theorem vertexDirac_chain_of_next (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    {p q : Fin Γ.g.nH} (hpq : nextQuark p = some q) (σ : Assign Γ)
    (ℓ : FullLoop Γ) (ρL ρR : Fin 4) :
    vertexDirac t σ ℓ ρL ρR (Γ.g.vtx q) =
      chainVtxMat t σ ρL ρR (Γ.g.vtx q) (spinOf σ q) (spinOf σ (Γ.g.pair p)) :=
  vertexDirac_chain_lowOrder hD hk t hpq (fun _ hv => by
    obtain ⟨g, _, _, hg⟩ := findField_gluon_of_qqg hD hv
    exact ⟨g, hg⟩) σ ℓ ρL ρR

/-- **[R.15c.1.h250]** Each gluon line at low order has the spin Kronecker delta of a
target line, times its line colour factor. -/
theorem lineFactor_gluon_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) {g : Fin Γ.g.nH} (hg : Γ.g.field g = .gluon) :
    lineFactor t σ ℓ η g =
      (if spinOf σ g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0) * lineColor σ g := by
  rcases (line_species_lowOrder hD hk).2 g hg with ht | ht <;>
    simp [lineFactor, gluonLineNum, lineColor, spinOf, hg, ht] <;> rfl

/-- **[R.15c.1.h251]** A nonzero colour factor forces the line colour deltas to be one,
also after lifting a spin function. -/
theorem lineColor_liftSpin_eq_one (t : Term Γ) (σ : Assign Γ) (s : Fin Γ.g.nH → Fin 4)
    (hc : colorFactorD t σ ≠ 0) {h : Fin Γ.g.nH} (hh : h < Γ.g.pair h) :
    lineColor (liftSpin σ s) h = 1 := by
  have hcolor (j : Fin Γ.g.nH) : (liftSpin σ s j).2 = (σ j).2 := by
    unfold liftSpin
    split <;> rfl
  have he : lineColor (liftSpin σ s) h = lineColor σ h := by
    cases hf : Γ.g.field h <;> simp only [lineColor, hf, hcolor]
  have hne : lineColor σ h ≠ 0 := by
    intro hz
    apply hc
    rw [colorFactorD_eq_vertexLine, Finset.prod_eq_zero (by simp [hh]) hz, mul_zero]
  rw [he]
  cases hf : Γ.g.field h <;> simp only [lineColor, hf] at hne ⊢ <;>
    split_ifs at hne ⊢ <;> simp_all

/-- **[R.15c.1.h251]** Lifting a free spin function recovers its assigned spins on every
half-edge. -/
theorem spinOf_liftSpin_of_mem_freeSet {σ : Assign Γ} {s : Fin Γ.g.nH → Fin 4}
    (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ))) : spinOf (liftSpin σ s) = s := by
  funext h
  by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
  · have hh := mem_freeSet.1 hs h (by simp [freeHE, ht])
    simpa only [spinOf, liftSpin, ht, if_true] using hh.symm
  · cases hsp : isSpinful (Γ.g.field h)
    · have hh := mem_freeSet.1 hs h (by simp [freeHE, ht, hsp])
      simpa only [spinOf, liftSpin, ht, if_false, spin4_of_not_spinful _ hsp] using hh.symm
    · simp only [spinOf, liftSpin, ht, if_false, spin4_ofSpin4 _ hsp]

/-- **[R.15c.1.h253]** The gluon half-edges at the chain ends of the target gluon lines. -/
def freeGluons : List (Fin Γ.g.nH) :=
  (List.finRange Γ.g.nH).filter fun g =>
    Γ.g.kind (Γ.g.vtx g) != .target && Γ.g.field g == .gluon

/-- **[R.15c.1.h253]** Each free spin label is either a non-target gluon or an interior
quark or antiquark junction of an open chain. Each label occurs once. -/
theorem freeHE_openChains_lowOrder (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) :
    let Q := hss.flatMap List.tail
    let A := (hss.flatMap List.dropLast).map Γ.g.pair
    freeHE (Γ := Γ) = (freeGluons ++ (Q ++ A)).toFinset ∧
      (freeGluons ++ (Q ++ A)).Nodup := by
  classical
  let Q := hss.flatMap List.tail
  let P := hss.flatMap List.dropLast
  let A := P.map Γ.g.pair
  change freeHE = (freeGluons ++ (Q ++ A)).toFinset ∧ (freeGluons ++ (Q ++ A)).Nodup
  have hG (j : Fin Γ.g.nH) : j ∈ freeGluons ↔
      Γ.g.kind (Γ.g.vtx j) ≠ .target ∧ Γ.g.field j = .gluon := by simp [freeGluons]
  obtain ⟨hQnd, _, hQnt, _⟩ := openChains_tails_lowOrder hD hk h
  have hQf (j) (hj : j ∈ Q) : ∃ f, Γ.g.field j = .quark f := by
    obtain ⟨hs, hm, hjs⟩ := List.mem_flatMap.mp hj
    exact openChains_flatten_quark h (List.mem_flatten.mpr ⟨hs, hm, List.mem_of_mem_tail hjs⟩)
  have hA (j) (hj : j ∈ A) :
      (∃ f, Γ.g.field j = .antiquark f) ∧ Γ.g.kind (Γ.g.vtx j) ≠ .target := by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hj
    obtain ⟨hs, hm, hps⟩ := List.mem_flatMap.mp hp
    obtain ⟨f, hf⟩ := openChains_flatten_quark h
      (List.mem_flatten.mpr ⟨hs, hm, List.mem_of_mem_dropLast hps⟩)
    obtain ⟨h0, rfl, _, _⟩ := openChains_head_quark h hm
    obtain ⟨q, hstep⟩ := walkQuark_next_of_mem_dropLast _ hps
    obtain ⟨he, _, _⟩ := nextQuark_spec' p q hstep
    refine ⟨⟨f, by rw [hD.wf.dual, hf]; rfl⟩, fun ht => ?_⟩
    exact (nextQuark_inj_lowOrder hD hk hstep hstep).2 (he.symm ▸ ht)
  constructor
  · ext j
    simp only [freeHE, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
      List.mem_append, hG]
    constructor
    · rintro ⟨hnt, hsp⟩
      cases hf : Γ.g.field j with
      | quark f =>
        obtain ⟨h0, ht, h0f, hj⟩ := quark_mem_target_walk_lowOrder hD hk hbub hf
        have hm := openChains_complete hD h ht h0f
        rcases List.mem_cons.mp hj with rfl | hj
        · exact (hnt ht).elim
        · exact Or.inr (Or.inl (List.mem_flatMap.mpr ⟨_, hm, hj⟩))
      | antiquark f =>
        have hp : Γ.g.field (Γ.g.pair j) = .quark f := by rw [hD.wf.dual, hf]; rfl
        obtain ⟨h0, ht, h0f, hj⟩ := quark_mem_target_walk_lowOrder hD hk hbub hp
        have hm := openChains_complete hD h ht h0f
        have hlast := (target_walk_lowOrder hD hk ht h0f).2.2.1
        have hj' := List.mem_dropLast_of_mem_of_ne_getLast? hj fun he => by
          apply hnt
          simpa only [Γ.g.pair_invol] using hlast _ he.symm
        exact Or.inr (Or.inr (List.mem_map.mpr
          ⟨_, List.mem_flatMap.mpr ⟨_, hm, hj'⟩, Γ.g.pair_invol j⟩))
      | gluon => exact Or.inl ⟨hnt, rfl⟩
      | _ => simp [hf, isSpinful] at hsp
    · rintro (⟨hnt, hf⟩ | hj | hj)
      · exact ⟨hnt, by simp [hf, isSpinful]⟩
      · obtain ⟨f, hf⟩ := hQf j hj
        exact ⟨hQnt j hj, by simp [hf, isSpinful]⟩
      · obtain ⟨⟨f, hf⟩, hnt⟩ := hA j hj
        exact ⟨hnt, by simp [hf, isSpinful]⟩
  · have hPsub : P.Sublist hss.flatten := by
      rw [List.flatten_eq_flatMap]
      exact List.Sublist.flatMap_right _ fun hs _ => List.dropLast_sublist hs
    have hAnd : A.Nodup := ((openChains_flatten_nodup hD hk h).sublist hPsub).map
      (Function.Involutive.injective Γ.g.pair_invol)
    rw [List.nodup_append, List.nodup_append]
    refine ⟨(List.nodup_finRange _).filter _, ⟨hQnd, hAnd, ?_⟩, ?_⟩
    · intro j hj k hk' he
      subst k
      obtain ⟨f, hf⟩ := hQf j hj
      obtain ⟨⟨f', hf'⟩, _⟩ := hA j hk'
      rw [hf] at hf'
      cases hf'
    · intro j hj k hk' he
      subst k
      have hg := ((hG j).mp hj).2
      rcases List.mem_append.mp hk' with hm | hm
      · obtain ⟨f, hf⟩ := hQf j hm
        rw [hg] at hf
        cases hf
      · obtain ⟨⟨f, hf⟩, _⟩ := hA j hm
        rw [hg] at hf
        cases hf

/-- **[R.15c.1.h254]** Reindexing the low-order gluon lines by their chain ends gives one
delta per non-target gluon spin, fixed to its target label. -/
theorem prod_lineFactor_gluon_freeGluons (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (σ : Assign Γ) (hc : colorFactorD t σ ≠ 0) {s : Fin Γ.g.nH → Fin 4}
    (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ))) (ℓ : FullLoop Γ) (η : ℝ) :
    (∏ r ∈ Finset.univ.filter (fun r : Fin Γ.g.nH => r < Γ.g.pair r ∧
      Γ.g.field r = .gluon), lineFactor t (liftSpin σ s) ℓ η r) =
      (freeGluons.map fun g => if s g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0).prod := by
  classical
  let rep : Fin Γ.g.nH → Fin Γ.g.nH := fun g => min g (Γ.g.pair g)
  let chainEnd : Fin Γ.g.nH → Fin Γ.g.nH := fun r =>
    if Γ.g.kind (Γ.g.vtx r) = .target then Γ.g.pair r else r
  have hd (g) (hg : Γ.g.field g = .gluon) : Γ.g.field (Γ.g.pair g) = .gluon := by
    rw [hD.wf.dual, hg]
    rfl
  have ht (g) (hg : Γ.g.field g = .gluon) (hnt : Γ.g.kind (Γ.g.vtx g) ≠ .target) :
      Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target :=
    ((line_species_lowOrder hD hk).2 g hg).resolve_left hnt
  have hnd : (freeGluons (Γ := Γ)).Nodup := (List.nodup_finRange _).filter _
  rw [← List.prod_toFinset _ hnd]
  refine Finset.prod_bij' (fun r _ => chainEnd r) (fun g _ => rep g) ?_ ?_ ?_ ?_ ?_
  · intro r hr
    have hf := (Finset.mem_filter.mp hr).2.2
    by_cases hrt : Γ.g.kind (Γ.g.vtx r) = .target
    · simp [freeGluons, chainEnd, hrt, hD.wf.no_target_selfloop r hrt, hd r hf]
    · simp [freeGluons, chainEnd, hrt, hf]
  · intro g hg
    have hg' : Γ.g.kind (Γ.g.vtx g) ≠ .target ∧ Γ.g.field g = .gluon := by
      simpa [freeGluons] using hg
    rcases lt_or_gt_of_ne (Ne.symm (hD.wf.no_external g)) with he | he
    · simp [rep, min_eq_left he.le, he, hg'.2]
    · simp [rep, min_eq_right he.le, Γ.g.pair_invol, he, hd g hg'.2]
  · intro r hr
    have hl := (Finset.mem_filter.mp hr).2.1
    by_cases hrt : Γ.g.kind (Γ.g.vtx r) = .target
    · simp [rep, chainEnd, hrt, Γ.g.pair_invol, min_eq_right hl.le]
    · simp [rep, chainEnd, hrt, min_eq_left hl.le]
  · intro g hg
    have he : Γ.g.kind (Γ.g.vtx g) ≠ .target ∧ Γ.g.field g = .gluon := by
      simpa [freeGluons] using hg
    rcases min_choice g (Γ.g.pair g) with hm | hm
    · simp [rep, chainEnd, hm, he.1]
    · simp [rep, chainEnd, hm, ht g he.2 he.1, Γ.g.pair_invol]
  · intro r hr
    obtain ⟨hl, hf⟩ := (Finset.mem_filter.mp hr).2
    rw [lineFactor_gluon_lowOrder hD hk t _ ℓ η hf, lineColor_liftSpin_eq_one t σ s hc hl,
      mul_one, spinOf_liftSpin_of_mem_freeSet hs]
    by_cases hrt : Γ.g.kind (Γ.g.vtx r) = .target
    · have he := mem_freeSet.mp hs r (by simp [freeHE, hrt])
      simp [chainEnd, hrt, Γ.g.pair_invol, he, eq_comm]
    · have he := mem_freeSet.mp hs (Γ.g.pair r) (by simp [freeHE, ht r hf hrt])
      simp [chainEnd, hrt, he]

/-- **[R.15c.1.h255]** Joining two paths at a spin junction multiplies their entry products. -/
theorem pathProd_append_join (s : Fin Γ.g.nH → Fin 4)
    (Ms Ns : List (Matrix (Fin 4) (Fin 4) ℂ)) (cs ds : List (Fin Γ.g.nH)) (c : Fin Γ.g.nH)
    (a b : Fin 4) (hl : cs.length + 1 = Ms.length) :
    pathProd s (Ms ++ Ns) (cs ++ c :: ds) a b =
      pathProd s Ms cs a (s c) * pathProd s Ns ds (s c) b := by
  induction Ms generalizing cs a with
  | nil => simp at hl
  | cons M Ms ih =>
    cases cs with
    | nil =>
      cases Ms with
      | nil =>
        rw [List.singleton_append, List.nil_append, pathProd_cons_cons]
        rfl
      | cons N Ns => simp at hl
    | cons e es =>
      simp only [List.cons_append, pathProd_cons_cons]
      rw [ih es (s e) (by simpa using hl), mul_assoc]

/-- **[R.15c.1.h255]** The matrices of an open walk in product order, with the final
quark line on the left. -/
noncomputable def chainPathMatrices
    (P V : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ) :
    Fin Γ.g.nH → List (Fin Γ.g.nH) → List (Matrix (Fin 4) (Fin 4) ℂ)
  | p, [] => [P p]
  | p, q :: qs => chainPathMatrices P V q qs ++ [V q, P p]

/-- **[R.15c.1.h255]** The interior quark and antiquark junctions in matrix-product order. -/
def chainJunctions : Fin Γ.g.nH → List (Fin Γ.g.nH) → List (Fin Γ.g.nH)
  | _, [] => []
  | p, q :: qs => chainJunctions q qs ++ [q, Γ.g.pair p]

/-- **[R.15c.1.h255]** A walk has one more matrix factor than interior junction. -/
theorem chainPathMatrices_length (P V : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ)
    (p : Fin Γ.g.nH) (ps : List (Fin Γ.g.nH)) :
    (chainJunctions p ps).length + 1 = (chainPathMatrices P V p ps).length := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih => simp only [chainJunctions, chainPathMatrices, List.length_append,
      List.length_cons, List.length_nil]; have := ih q; omega

/-- **[R.15c.1.h255]** The ordered junctions are a permutation of the quark tail and the
paired non-final outgoing half-edges. -/
theorem chainJunctions_perm (p : Fin Γ.g.nH) (ps : List (Fin Γ.g.nH)) :
    (chainJunctions p ps).Perm (ps ++ (p :: ps).dropLast.map Γ.g.pair) := by
  induction ps generalizing p with
  | nil => rfl
  | cons q qs ih =>
    simp only [chainJunctions, List.dropLast_cons_cons, List.map_cons, List.cons_append]
    exact List.perm_append_comm.trans
      ((ih q).cons _ |>.cons _ |>.trans (List.perm_middle.symm.cons q))

/-- **[R.15c.1.h255]** An ordered walk product is the scalar product of all its quark
line entries and of its vertex entries, whose incoming labels are paired preceding edges. -/
theorem pathProd_chainPathMatrices (P V : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ)
    (s : Fin Γ.g.nH → Fin 4) (p : Fin Γ.g.nH) (n : ℕ) :
    let ps := walkQuark n p
    pathProd s (chainPathMatrices P V p ps) (chainJunctions p ps)
        (s (Γ.g.pair (ps.getLastD p))) (s p) =
      ((p :: ps).map fun q => P q (s (Γ.g.pair q)) (s q)).prod *
        ((p :: ps).zip ps |>.map fun (q, r) => V r (s r) (s (Γ.g.pair q))).prod := by
  induction n generalizing p with
  | zero => simp [walkQuark, chainPathMatrices, chainJunctions, pathProd]
  | succ n ih =>
    cases he : nextQuark p with
    | none => simp [walkQuark, he, chainPathMatrices, chainJunctions, pathProd]
    | some q =>
      dsimp only
      rw [walkQuark, he]
      simp only [chainPathMatrices, chainJunctions, List.cons_append, List.getLastD_cons,
        List.map_cons, List.prod_cons, List.zip_cons_cons]
      rw [pathProd_append_join s _ _ _ _ q _ _ (chainPathMatrices_length P V q _)]
      rw [ih q]
      simp only [pathProd_cons_cons, pathProd, List.map_cons, List.prod_cons]
      ring

/-- **[R.15c.1.h256]** The path data of an open chain, with end labels fixed by the target. -/
noncomputable def openChainPath
    (P V : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ) (s₀ : Fin Γ.g.nH → Fin 4) :
    List (Fin Γ.g.nH) → PathData (Fin Γ.g.nH)
  | [] => ⟨[], [], 0, 0⟩
  | p :: ps =>
    ⟨chainPathMatrices P V p ps, chainJunctions p ps, s₀ (Γ.g.pair (ps.getLastD p)), s₀ p⟩

/-- **[R.15c.1.h256]** The junctions of the ordered paths enumerate the free quark labels. -/
theorem openChainPath_junctions_perm
    (P V : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ) (s₀ : Fin Γ.g.nH → Fin 4)
    (hss : List (List (Fin Γ.g.nH))) :
    (hss.flatMap fun hs => (openChainPath P V s₀ hs).cs).Perm
      (hss.flatMap List.tail ++ (hss.flatMap List.dropLast).map Γ.g.pair) := by
  induction hss with
  | nil => rfl
  | cons hs rest ih =>
    have hh : (openChainPath P V s₀ hs).cs.Perm (hs.tail ++ hs.dropLast.map Γ.g.pair) := by
      cases hs with
      | nil => rfl
      | cons p ps => exact chainJunctions_perm p ps
    simp only [List.flatMap_cons, List.map_append]
    refine (hh.append ih).trans ?_
    simp only [List.append_assoc]
    exact (List.perm_append_comm_assoc _ _ _).append_left _

/-- **[R.15c.1.h256]** Once the target gluon deltas are satisfied, every chain vertex matrix
is fixed by the target spin assignment and the photon labels. -/
theorem chainVtxMat_liftSpin_target (t : Term Γ) (σ : Assign Γ) (ρL ρR : Fin 4)
    {s : Fin Γ.g.nH → Fin 4} (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)))
    (hg : ∀ g ∈ freeGluons (Γ := Γ), s g = spinOf σ (Γ.g.pair g)) (v : Fin Γ.g.nV) :
    chainVtxMat t (liftSpin σ s) ρL ρR v =
      chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR v := by
  cases hv : Γ.g.kind v <;> simp only [chainVtxMat, hv]
  split
  · rename_i g he
    obtain ⟨hgv, hgf⟩ := findField_spec' _ _ _ he
    have ht : Γ.g.kind (Γ.g.vtx g) ≠ .target := by simp [hgv, hv]
    have hsp : isSpinful (Γ.g.field g) = true := by simp [hgf, isSpinful]
    have hsg := hg g (by simp [freeGluons, ht, hgf])
    rw [spinOf_liftSpin_of_mem_freeSet hs, hsg]
    simp only [spinOf, liftSpin, ht, if_false, spin4_ofSpin4 _ hsp]
  · rfl

/-- **[R.15c.1.h256]** On a walk with the target gluon deltas satisfied, the vertex entries
pair each outgoing quark with the antiquark half-edge of the preceding line. -/
theorem prod_vertexDirac_walk (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ)
    (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    {s : Fin Γ.g.nH → Fin 4} (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)))
    (hg : ∀ g ∈ freeGluons (Γ := Γ), s g = spinOf σ (Γ.g.pair g))
    (n : ℕ) (p : Fin Γ.g.nH) :
    let ps := walkQuark n p
    (ps.map fun q => vertexDirac t (liftSpin σ s) ℓ ρL ρR (Γ.g.vtx q)).prod =
      (((p :: ps).zip ps).map fun (q, r) =>
        chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR (Γ.g.vtx r)
          (s r) (s (Γ.g.pair q))).prod := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases he : nextQuark p with
    | none => simp [walkQuark, he]
    | some q =>
      simp only [walkQuark, he, List.map_cons, List.prod_cons, List.zip_cons_cons]
      rw [vertexDirac_chain_of_next hD hk t he,
        chainVtxMat_liftSpin_target t σ ρL ρR hs hg, spinOf_liftSpin_of_mem_freeSet hs]
      exact congrArg (_ * ·) (ih q)

/-- **[R.15c.1.h257]** The Dirac body on a free spin function is the product of the
target-gluon deltas and the ordered entry products of the open quark chains. -/
theorem diracBody_liftSpin_eq_paths (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) (σ : Assign Γ) (hc : colorFactorD t σ ≠ 0)
    (ℓ : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) {s : Fin Γ.g.nH → Fin 4}
    (hs : s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ))) :
    let V := fun q => chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR (Γ.g.vtx q)
    let path := openChainPath (quarkLineMat t ℓ η) V (spinOf σ)
    diracBody t (liftSpin σ s) ℓ η ρL ρR =
      (freeGluons.map fun g => if s g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0).prod *
        (hss.map fun qs => let p := path qs; pathProd s p.Ms p.cs p.a p.b).prod := by
  classical
  let P := quarkLineMat t ℓ η
  let V := fun q => chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR (Γ.g.vtx q)
  let path := openChainPath P V (spinOf σ)
  let Δ := (freeGluons.map fun g => if s g = spinOf σ (Γ.g.pair g) then (1 : ℂ) else 0).prod
  change diracBody t (liftSpin σ s) ℓ η ρL ρR =
    Δ * (hss.map fun qs => let p := path qs; pathProd s p.Ms p.cs p.a p.b).prod
  by_cases hg : ∀ g ∈ freeGluons (Γ := Γ), s g = spinOf σ (Γ.g.pair g)
  · have hl (q : Fin Γ.g.nH) : min q (Γ.g.pair q) < Γ.g.pair (min q (Γ.g.pair q)) := by
      rcases lt_or_gt_of_ne (Ne.symm (hD.wf.no_external q)) with hq | hq
      · simpa [min_eq_left hq.le] using hq
      · simpa [min_eq_right hq.le, Γ.g.pair_invol] using hq
    have hline (q : Fin Γ.g.nH) : P q (s (Γ.g.pair q)) (s q) *
        lineColor (liftSpin σ s) (min q (Γ.g.pair q)) = P q (s (Γ.g.pair q)) (s q) := by
      rw [lineColor_liftSpin_eq_one t σ s hc (hl q), mul_one]
    let F := fun q => vertexDirac t (liftSpin σ s) ℓ ρL ρR (Γ.g.vtx q)
    let K := fun q => P q (s (Γ.g.pair q)) (s q)
    have hpath (qs) (hm : qs ∈ hss) : let p := path qs
        pathProd s p.Ms p.cs p.a p.b = (qs.map K).prod * (qs.tail.map F).prod := by
      obtain ⟨q, rfl, ht, ⟨f, hf⟩⟩ := openChains_head_quark h hm
      let ps := walkQuark Γ.g.nH q
      have hlast : (q :: ps).getLast? = some (ps.getLastD q) := by
        rw [List.getLast?_cons, List.getLastD_eq_getLast?]
      have ht' := (target_walk_lowOrder hD hk ht hf).2.2.1 _ hlast
      have hstart := mem_freeSet.mp hs q (by simp [freeHE, ht])
      have hend := mem_freeSet.mp hs (Γ.g.pair (ps.getLastD q))
        (fun hm => (Finset.mem_filter.mp hm).2.1 ht')
      change pathProd s (chainPathMatrices P V q ps) (chainJunctions q ps)
        (spinOf σ (Γ.g.pair (ps.getLastD q))) (spinOf σ q) =
        ((q :: ps).map K).prod * (ps.map F).prod
      rw [← hstart, ← hend, pathProd_chainPathMatrices]
      rw [prod_vertexDirac_walk hD hk t σ ℓ ρL ρR hs hg Γ.g.nH q]
    have hprod (f : Fin Γ.g.nH → ℂ) (g : List (Fin Γ.g.nH) → List (Fin Γ.g.nH)) :
        ((hss.flatMap g).map f).prod = (hss.map fun qs => ((g qs).map f).prod).prod := by
      simp [List.flatMap_def, List.prod_flatten, List.map_map, Function.comp_def]
    rw [diracBody_openChains hD hk hbub h, prod_lineFactor_gluon_freeGluons hD hk t σ hc hs,
      spinOf_liftSpin_of_mem_freeSet hs]
    change ((hss.flatMap List.tail).map F).prod *
      ((hss.flatten.map fun q => K q * lineColor (liftSpin σ s) (min q (Γ.g.pair q))).prod * Δ) = _
    rw [List.map_congr_left (fun q _ => hline q), List.flatten_eq_flatMap, hprod, hprod,
      List.map_congr_left hpath, List.prod_map_mul]
    dsimp only [id, K]
    ring
  · push_neg at hg
    obtain ⟨g, hgm, hne⟩ := hg
    have hΔ : Δ = 0 := List.prod_eq_zero (List.mem_map.mpr ⟨g, hgm, if_neg hne⟩)
    rw [diracBody_openChains hD hk hbub h, prod_lineFactor_gluon_freeGluons hD hk t σ hc hs]
    change _ * (_ * Δ) = Δ * _
    simp [hΔ]

/-- **[R.15c.1.h258]** The spin fibre sum is the product of the open-chain matrix entries
at the target spins, with target gluon spins supplied by the paired target half-edges. -/
theorem fibreSum_diracBody_openChains (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) (σ : Assign Γ) (hσ : tgtSpinOnly σ) (hc : colorFactorD t σ ≠ 0)
    (ℓ : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    let V := fun q => chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR (Γ.g.vtx q)
    let path := openChainPath (quarkLineMat t ℓ η) V (spinOf σ)
    ∑ σ' ∈ Finset.univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBody t σ' ℓ η ρL ρR =
      (hss.map fun qs => let p := path qs; p.Ms.prod p.a p.b).prod := by
  classical
  let P := quarkLineMat t ℓ η
  let V := fun q => chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR (Γ.g.vtx q)
  let path := openChainPath P V (spinOf σ)
  let paths := hss.map path
  have hp := (openChainPath_junctions_perm P V (spinOf σ) hss).append_left (freeGluons (Γ := Γ))
  obtain ⟨he, hnd⟩ := freeHE_openChains_lowOrder hD hk hbub h
  have hfree : freeHE = (freeGluons ++ paths.flatMap PathData.cs).toFinset := by
    rw [he, List.toFinset_eq_of_perm _ _ hp.symm]
    simp [paths, path, List.flatMap_map, Function.comp_def]
  have hnd' : (freeGluons ++ paths.flatMap PathData.cs).Nodup := by
    simpa [paths, List.flatMap_map, Function.comp_def] using hp.nodup_iff.mpr hnd
  have hlen : ∀ p ∈ paths, p.cs.length + 1 = p.Ms.length := by
    intro p hp'
    obtain ⟨qs, hqs, rfl⟩ := List.mem_map.mp hp'
    obtain ⟨q, rfl, _, _⟩ := openChains_head_quark h hqs
    exact chainPathMatrices_length P V _ _
  refine (fibreSum_diracBody_eq_prodChains t σ hσ ℓ η ρL ρR freeGluons
    (fun g => spinOf σ (Γ.g.pair g)) paths hfree hnd' hlen (fun s hs => ?_)).trans ?_
  · simpa [paths, List.map_map, Function.comp_def] using
      diracBody_liftSpin_eq_paths hD hk hbub h σ hc ℓ η ρL ρR hs
  · simp [paths, path, P, V, List.map_map, Function.comp_def]

end GE

end DISFact
