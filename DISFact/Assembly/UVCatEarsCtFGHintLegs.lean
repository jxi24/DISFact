import DISFact.Assembly.UVCatEarsCtFGHintMeas

/-!
# [R.15a.3.E.h2w76]–[R.15a.3.E.h2w77] Target-factor integrability for two-chain cat's-ears graphs

Steps (ii)(a)+(b) of the `hint` input of [R.15a.3.E.h2w44] (B67): reindexing the loop variables
of a two-loop graph without cut lines to `(ℝ×(ℝ×ℝ²))²` ([R.15a.3.E.h2w76]), and integrability of
the target factor of a base term whose four target legs are `±(ℓ_a + n q)`, `±(ℓ_a + (n+1) q)` on
one loop and `±(ℓ_b + n' q)`, `±(ℓ_b + (n'−1) q)` on the other ([R.15a.3.E.h2w77], from
[R.15a.3.E.h2w74], [R.15a.3.E.h2w75]).
-/

open MeasureTheory Filter Topology DISFact.GE

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w76] Reindexing a finite product** along `e : ι' ≃ ι` is volume preserving. -/
theorem measurePreserving_reindex {ι ι' M : Type*} [Fintype ι] [Fintype ι'] [MeasureSpace M] [SigmaFinite (volume : Measure M)] (e : ι' ≃ ι) :
    MeasurePreserving (fun x : ι → M => fun i => x (e i)) volume volume := by
  convert (volume_measurePreserving_piCongrLeft (fun _ : ι => M) e).symm using 1
  funext x i
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, Equiv.piCongrLeft']

/-- **[R.15a.3.E.h2w76]** `(k⁺, k⁻, k_T)` coordinates as a light-cone vector. -/
def toLC (x : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) : LC := ⟨x.1, x.2.1, x.2.2⟩

/-- **[R.15a.3.E.h2w76]** Each leg of [R.15a.3.E.h2w74] is continuous. -/
theorem continuous_twoLoopLeg (y y' : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) (i : Fin 4) : Continuous (twoLoopLeg y y' i) := by
  have : twoLoopLeg y y' i = fun z => ![z.1, z.1 + y, z.2, z.2 + y'] i := rfl
  rw [this]
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.add continuous_const
  · exact continuous_snd
  · exact continuous_snd.add continuous_const

/-- **[R.15a.3.E.h2w76]** The leg weight is even. -/
theorem legW_zsmul_sign (mu : ℝ) (s : ℤ) (hs : s = 1 ∨ s = -1) (x : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) :
    legW mu ((s : ℝ) * x.1, ((s : ℝ) * x.2.1, (s : ℝ) • x.2.2)) = legW mu x := by
  rcases hs with rfl | rfl <;> simp [legW]

/-- **[R.15a.3.E.h2w76] Reindexing two loops' variables**: for free-loop indices `F` matched to the
loops by `ι`, `(ℓ, m) ↦ ((ℓ_a⁺, m_{ι a}, ℓ_{a,T}), (ℓ_b⁺, m_{ι b}, ℓ_{b,T})) + u` is measure
preserving onto `(ℝ×(ℝ×ℝ²))²` when `a ≠ b` are the two loops. -/
theorem measurePreserving_loopsLX {n : ℕ} {F : Type*} [Fintype F] (ι : Fin n ≃ F) (hn : n = 2)
    {a b : Fin n} (hab : a ≠ b) (u : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))) :
    MeasurePreserving (fun z : (Fin n → LF.Momentum) × (F → ℝ) =>
      (u + (((z.1 a).1, (z.2 (ι a), (z.1 a).2)), ((z.1 b).1, (z.2 (ι b), (z.1 b).2)))))
      ((volume : Measure (Fin n → LF.Momentum)).prod volume) volume := by
  have hinj : Function.Injective (![a, b] : Fin 2 → Fin n) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  let e : Fin 2 ≃ Fin n := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hn]⟩)
  have h1 := measurePreserving_reindex (M := LF.Momentum) e
  have h2 := measurePreserving_reindex (M := ℝ) (e.trans ι)
  have : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2)))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have : (volume : Measure ((ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  have h4 := (measurePreserving_add_left (volume : Measure ((ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))))) u).comp
    (measurePreserving_twoLoopLX.comp (h1.prod h2))
  convert h4 using 1
  funext z
  rfl

/-- **[R.15a.3.E.h2w77]** Componentwise equality of light-cone vectors. -/
theorem lc_eq_of {k k' : LC} (h1 : k.plus = k'.plus) (h2 : k.minus = k'.minus)
    (h3 : k.perp = k'.perp) : k = k' := by
  cases k; cases k'; simp_all

/-- **[R.15a.3.E.h2w77] Target factor on two independent target-leg loops is integrable**: if the four target
legs `h₀, h₁` (left) and `h₂, h₃` (right) carry `s ℓ_a + n q`, `−(s ℓ_a + (n+1) q)`, `s' ℓ_b + n' q`,
`−(s' ℓ_b + (n'−1) q)` (`s, s' = ±1`), `q⁺ ≠ 0`, `−q⁺ ≠ P⁺`, and the family `L` of loop momenta carries the
measure to Lebesgue measure in `(ℓ_a, ℓ_b)`. Any number of loops; the others do not enter. -/
theorem integrable_targetFactor_twoLeg {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus)
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (L : X → FullLoop Γ) (vT : Fin Γ.g.nV)
    (h0 h1 h2 h3 : Fin Γ.g.nH)
    (hperm : (targetFactorEdges (Term.base k R) vT).Perm [h0, h1, h2, h3])
    (hd : [h0, h1, h2, h3].Nodup)
    (hs0 : Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true) (hs1 : Γ.side (Γ.g.vtx (Γ.g.pair h1)) = true)
    (hs2 : Γ.side (Γ.g.vtx (Γ.g.pair h2)) = false) (hs3 : Γ.side (Γ.g.vtx (Γ.g.pair h3)) = false)
    {a b : Fin Γ.g.loops} (hΦ : ∀ w : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))), MeasurePreserving (fun x => w +
      (((L x a).plus, ((L x a).minus, (L x a).perp)), ((L x b).plus, ((L x b).minus, (L x b).perp)))) μ volume)
    (s s' : ℤ) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hc0 : R.loopCoeff h0 = s • Pi.single a 1) (hc1 : R.loopCoeff h1 = -(s • Pi.single a 1))
    (hc2 : R.loopCoeff h2 = s' • Pi.single b 1) (hc3 : R.loopCoeff h3 = -(s' • Pi.single b 1))
    (hn1 : R.qCoeff h1 = -R.qCoeff h0 - 1) (hn3 : R.qCoeff h3 = 1 - R.qCoeff h2)
    (σ : Assign Γ) :
    Integrable (fun x => targetFactor (Term.base k R) σ (L x) vT) μ := by
  have hnd : (targetFactorEdges (Term.base k R) vT).Nodup := hperm.nodup_iff.2 hd
  have hmem : ∀ h ∈ targetFactorEdges (Term.base k R) vT, h = h0 ∨ h = h1 ∨ h = h2 ∨ h = h3 :=
    fun h hh => by simpa using hperm.subset hh
  simp only [List.nodup_cons, List.mem_cons, List.mem_singleton, not_or] at hd
  obtain ⟨⟨h01, h02, h03, -⟩, ⟨h12, h13, -⟩, ⟨h23, -⟩, -⟩ := hd
  let qX : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) := (k.q.plus, (k.q.minus, k.q.perp))
  let y : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) := (s : ℝ) • qX
  let y' : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) := (-(s' : ℝ)) • qX
  let u : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) := (((s * R.qCoeff h0 : ℤ) : ℝ) • qX, ((s' * R.qCoeff h2 : ℤ) : ℝ) • qX)
  let φ : Fin Γ.g.nH → Fin 4 := fun h =>
    if h = h0 then 0 else if h = h1 then 1 else if h = h2 then 2 else 3
  let sg : Fin 4 → ℤ := ![s, -s, -s', s']
  have hsg : ∀ i, sg i = 1 ∨ sg i = -1 := by
    intro i; fin_cases i <;> simp [sg] <;> omega
  let legs := (targetFactorEdges (Term.base k R) vT).map
    fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))
  let edge : Fin legs.length → Fin Γ.g.nH := fun j =>
    (targetFactorEdges (Term.base k R) vT).get (Fin.cast (List.length_map _) j)
  have hedge : ∀ j, edge j ∈ targetFactorEdges (Term.base k R) vT := fun j => List.get_mem _ _
  have hcase : ∀ j, (edge j = h0 ∧ φ (edge j) = 0) ∨ (edge j = h1 ∧ φ (edge j) = 1) ∨
      (edge j = h2 ∧ φ (edge j) = 2) ∨ (edge j = h3 ∧ φ (edge j) = 3) := by
    intro j
    rcases hmem _ (hedge j) with h | h | h | h <;> rw [h] <;>
      simp [φ, h01, h02, h03, h12, h13, h23, Ne.symm h01, Ne.symm h02, Ne.symm h03, Ne.symm h12,
        Ne.symm h13, Ne.symm h23]
  have hinj : Function.Injective fun j => φ (edge j) := by
    intro i j hij
    have he : edge i = edge j := by
      rcases hcase i with ⟨hi, hi'⟩ | ⟨hi, hi'⟩ | ⟨hi, hi'⟩ | ⟨hi, hi'⟩ <;>
      rcases hcase j with ⟨hj, hj'⟩ | ⟨hj, hj'⟩ | ⟨hj, hj'⟩ | ⟨hj, hj'⟩ <;>
      simp only at hij <;> simp_all
    have := (List.Nodup.get_inj_iff hnd).1 he
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  have hlen : legs.length = 4 := by simp [legs, hperm.length_eq]
  let π : Fin legs.length ≃ Fin 4 := Equiv.ofBijective _
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨hinj, by simp [hlen]⟩)
  let G : (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) × (ℝ × (ℝ × EuclideanSpace ℝ (Fin 2))) → Fin legs.length → LC := fun X j =>
    lcZsmul (sg (π j)) (toLC (twoLoopLeg y y' (π j) X))
  have hy : y.1 ≠ 0 := by
    simp only [y, qX, Prod.smul_fst, smul_eq_mul]
    rcases hs with rfl | rfl <;> simpa using hq
  have hy' : y'.1 ≠ 0 := by
    simp only [y', qX, Prod.smul_fst, smul_eq_mul]
    rcases hs' with rfl | rfl <;> simpa using hq
  have hspec : ∀ j, (legs.get j).1 = Γ.g.field (edge j) := fun j => by
    simp [legs, edge, List.get_eq_getElem]
  have hside : ∀ j, (legs.get j).2 = Γ.side (Γ.g.vtx (Γ.g.pair (edge j))) := fun j => by
    simp [legs, edge, List.get_eq_getElem]
  have hI := integrable_amp_twoLoop hT legs
    (fun j => cast (congrArg FieldKind.spinIdx (hspec j).symm) (σ (edge j)).1)
    (fun j => cast (congrArg FieldKind.colorIdx (hspec j).symm) (toColorIdx _ (σ (edge j)).2))
    G (fun j => continuous_const.mul (continuous_twoLoopLeg y y' _).fst)
    (fun j => continuous_const.mul (continuous_twoLoopLeg y y' _).snd.fst)
    (fun j => by
      show Continuous fun X => ((sg (π j) : ℤ) : ℝ) • (twoLoopLeg y y' (π j) X).2.2
      exact (continuous_twoLoopLeg y y' (π j)).snd.snd.const_smul ((sg (π j) : ℤ) : ℝ)) y y' hy hy' π
    (fun X j => by
      show |(sg (π j) : ℝ) * _| = _
      rw [abs_mul]
      rcases hsg (π j) with h | h <;> simp [h, toLC])
    (fun X j => legW_zsmul_sign _ _ (hsg _) _)
    (Eventually.of_forall fun X => by
      rw [Finset.sum_filter, ← π.symm.sum_comp, Fin.sum_univ_four]
      have hpe : ∀ i, φ (edge (π.symm i)) = i := fun i => π.apply_symm_apply i
      have e0 := hpe 0; have e1 := hpe 1; have e2 := hpe 2; have e3 := hpe 3
      have c0 := hcase (π.symm 0); have c1 := hcase (π.symm 1); have c2 := hcase (π.symm 2)
      have c3 := hcase (π.symm 3)
      simp only [hside, G, Equiv.apply_symm_apply]
      rcases c0 with ⟨d0, _⟩ | ⟨_, d0⟩ | ⟨_, d0⟩ | ⟨_, d0⟩ <;> (try (rw [e0] at d0; simp at d0)) <;>
      rcases c1 with ⟨_, d1⟩ | ⟨d1, _⟩ | ⟨_, d1⟩ | ⟨_, d1⟩ <;> (try (rw [e1] at d1; simp at d1)) <;>
      rcases c2 with ⟨_, d2⟩ | ⟨_, d2⟩ | ⟨d2, _⟩ | ⟨_, d2⟩ <;> (try (rw [e2] at d2; simp at d2)) <;>
      rcases c3 with ⟨_, d3⟩ | ⟨_, d3⟩ | ⟨_, d3⟩ | ⟨d3, _⟩ <;> (try (rw [e3] at d3; simp at d3))
      rw [d0, d1, d2, d3, hs0, hs1, hs2, hs3]
      simp only [ite_true, Bool.false_eq_true, ite_false, add_zero, sg, lcZsmul, toLC, twoLoopLeg,
        Matrix.cons_val_zero, Matrix.cons_val_one, Prod.fst_add, y, qX, Prod.smul_fst, smul_eq_mul]
      intro h
      apply htot
      rcases hs with rfl | rfl <;> push_cast at h ⊢ <;> linarith)
  refine (((hΦ u).integrable_comp_of_integrable hI).const_mul
    (fermionOrderSign (Term.base k R) vT)).congr (Eventually.of_forall fun z => ?_)
  simp only [Function.comp_apply, targetFactor, targetFactorOn]
  refine congrArg (_ * ·) ?_
  congr 1
  funext j
  have hG : G (u + (((L z a).plus, ((L z a).minus, (L z a).perp)), ((L z b).plus, ((L z b).minus, (L z b).perp)))) j
      = lcZsmul (sg (φ (edge j))) (toLC (twoLoopLeg y y' (φ (edge j))
        (u + (((L z a).plus, ((L z a).minus, (L z a).perp)), ((L z b).plus, ((L z b).minus, (L z b).perp)))))) := rfl
  rw [hG]
  rcases hcase j with ⟨he, hp⟩ | ⟨he, hp⟩ | ⟨he, hp⟩ | ⟨he, hp⟩ <;> rw [hp] <;>
    simp only [edge] at he <;> rw [he] <;>
    apply lc_eq_of <;>
    simp [Term.vertexMom, Term.base, MomSub.id_apply, lineMomentum, hs0, hs1, hs2, hs3, hc0, hc1,
      hc2, hc3, hn1, hn3, zlin, lcAdd, lcZsmul, lcNeg, toLC, twoLoopLeg, sg, u, y, y', qX,
      Pi.single_apply] <;>
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> push_cast <;>
    first | ring1 | module | (simp only [one_smul, neg_smul, smul_neg, neg_neg, sub_smul, add_smul,
      neg_add_rev, smul_add]; abel)

/-- **[R.15a.3.E.h2w77] Target factor of a two-chain base term is integrable**: on a graph with two
loops and no cut line, if the four target legs `h₀, h₁` (left) and `h₂, h₃` (right) carry
`s ℓ_a + n q`, `−(s ℓ_a + (n+1) q)`, `s' ℓ_b + n' q`, `−(s' ℓ_b + (n'−1) q)` (`s, s' = ±1`,
`a ≠ b`), `q⁺ ≠ 0` and `−q⁺ ≠ P⁺` (the total left plus momentum), then the target factor at the
hard map is integrable ([R.15a.3.E.h2w74], [R.15a.3.E.h2w76]). -/
theorem integrable_targetFactor_twoChain {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ)
    (hT : k.T.CollinearScaling) (hq : k.q.plus ≠ 0) (htot : -k.q.plus ≠ k.T.Pplus)
    (hL : Γ.g.loops = 2) {F : Type*} [Fintype F] (ι : Fin Γ.g.loops ≃ F) (vT : Fin Γ.g.nV)
    (h0 h1 h2 h3 : Fin Γ.g.nH)
    (hperm : (targetFactorEdges (Term.base k R) vT).Perm [h0, h1, h2, h3])
    (hd : [h0, h1, h2, h3].Nodup)
    (hs0 : Γ.side (Γ.g.vtx (Γ.g.pair h0)) = true) (hs1 : Γ.side (Γ.g.vtx (Γ.g.pair h1)) = true)
    (hs2 : Γ.side (Γ.g.vtx (Γ.g.pair h2)) = false) (hs3 : Γ.side (Γ.g.vtx (Γ.g.pair h3)) = false)
    {a b : Fin Γ.g.loops} (hab : a ≠ b) (s s' : ℤ) (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hc0 : R.loopCoeff h0 = s • Pi.single a 1) (hc1 : R.loopCoeff h1 = -(s • Pi.single a 1))
    (hc2 : R.loopCoeff h2 = s' • Pi.single b 1) (hc3 : R.loopCoeff h3 = -(s' • Pi.single b 1))
    (hn1 : R.qCoeff h1 = -R.qCoeff h0 - 1) (hn3 : R.qCoeff h3 = 1 - R.qCoeff h2)
    (σ : Assign Γ) :
    Integrable (fun z : (Fin Γ.g.loops → LF.Momentum) × (F → ℝ) =>
      targetFactor (Term.base k R) σ (fun j => ⟨(z.1 j).1, z.2 (ι j), (z.1 j).2⟩) vT)
      ((volume : Measure (Fin Γ.g.loops → LF.Momentum)).prod volume) :=
  integrable_targetFactor_twoLeg k R hT hq htot
    (fun (z : (Fin Γ.g.loops → LF.Momentum) × (F → ℝ)) j => ⟨(z.1 j).1, z.2 (ι j), (z.1 j).2⟩) vT h0 h1 h2 h3
    hperm hd hs0 hs1 hs2 hs3 (fun w => measurePreserving_loopsLX ι hL hab w) s s' hs hs' hc0 hc1 hc2 hc3 hn1
    hn3 σ

/-- **[R.15a.3.E.h2w77] Two chains on two loops**: if every coordinate vector `e_i` is `±c₀` or
`±c₂` (two loops), then `c₀ = s e_a`, `c₂ = s' e_b` with `a ≠ b`, `s, s' = ±1`. -/
theorem twoChain_coeffs {n : ℕ} (hn : n = 2) (c0 c2 : Fin n → ℤ)
    (hcoord : ∀ i : Fin n, Pi.single i 1 = c0 ∨ Pi.single i 1 = -c0 ∨ Pi.single i 1 = c2 ∨
      Pi.single i 1 = -c2) :
    ∃ a b : Fin n, a ≠ b ∧ ∃ s s' : ℤ, (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
      c0 = s • Pi.single a 1 ∧ c2 = s' • Pi.single b 1 := by
  subst hn
  have hi : (0 : Fin 2) ≠ 1 := by decide
  rcases hcoord 0 with h | h | h | h <;> rcases hcoord 1 with h' | h' | h' | h' <;>
  first
  | (exfalso; have x1 := congrFun h 0; have x2 := congrFun h' 0; have x3 := congrFun h 1;
      have x4 := congrFun h' 1; simp [Pi.single_apply] at x1 x2 x3 x4; omega)
  | (refine ⟨0, 1, hi, ?_⟩
     first
     | exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by rw [← h]; simp, by rw [← h']; simp⟩
     | exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by rw [← neg_neg c0, ← h]; simp, by rw [← h']; simp⟩
     | exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by rw [← h]; simp, by rw [← neg_neg c2, ← h']; simp⟩
     | exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by rw [← neg_neg c0, ← h]; simp,
         by rw [← neg_neg c2, ← h']; simp⟩)
  | (refine ⟨1, 0, hi.symm, ?_⟩
     first
     | exact ⟨1, 1, Or.inl rfl, Or.inl rfl, by rw [← h']; simp, by rw [← h]; simp⟩
     | exact ⟨-1, 1, Or.inr rfl, Or.inl rfl, by rw [← neg_neg c0, ← h']; simp, by rw [← h]; simp⟩
     | exact ⟨1, -1, Or.inl rfl, Or.inr rfl, by rw [← h']; simp, by rw [← neg_neg c2, ← h]; simp⟩
     | exact ⟨-1, -1, Or.inr rfl, Or.inr rfl, by rw [← neg_neg c0, ← h']; simp,
         by rw [← neg_neg c2, ← h]; simp⟩)

end DISFact.CtGraphs
