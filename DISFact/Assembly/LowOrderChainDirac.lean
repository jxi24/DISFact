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

end GE

end DISFact
