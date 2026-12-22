import DISFact.Assembly.UVCatEarsChange

/-!
# [R.15a.3.E.h2r] Routing independence of the counterterm cat's ears with one cut line

Step S3(b)(iii) of the E.h2 h2n plan (`NOTES/blockers/B67.md`, "E.h2 S3"), the `Cut` family: the
four `catEarsCtQuark…Cut` skeletons have one cut line `c` (on one ear) and two loops. For every
routing, the lines of the two ears carry `±` one loop momentum each (the combination tables of
[R.15a.3.E.h2q10] have one entry `±1` per row), so the cut line depends on one loop `j0` only, the
solve loops are `[j0]` and the other loop `j1` is free. At [GE.E14a] the cut line is on shell, so
its full momentum depends only on its light-front momentum; the line `d` of the other ear has minus
component `±m + const` in the free minus variable `m`. A one-dimensional change `m ↦ ±m + s`
then matches all line momenta, and [R.15a.3.E.h2q12m] gives equal pre-integrands.
-/

namespace DISFact.GE

open MeasureTheory

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2r0]** With two loops, any two distinct loops are all loops. -/
theorem two_cover (hL : Γ.g.loops = 2) {j0 j1 : Fin Γ.g.loops} (h : j0 ≠ j1)
    (j : Fin Γ.g.loops) : j = j0 ∨ j = j1 := by
  rcases j0 with ⟨a, ha⟩
  rcases j1 with ⟨b, hb⟩
  rcases j with ⟨c, hc⟩
  simp only [ne_eq, Fin.mk.injEq] at h ⊢
  omega

/-- **[R.15a.3.E.h2r1a]** Minus component of a line momentum. -/
theorem lineMomentum_minus' (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (lineMomentum R q h L).minus =
      ∑ j, (R.loopCoeff h j : ℝ) * (L j).minus + R.qCoeff h * q.minus := by
  simp [lineMomentum, lcAdd, zlin, lcZsmul]

/-- **[R.15a.3.E.h2r1b]** For loop momenta with the light-front components of `ℓ`, the plus and
transverse components of a line momentum are its light-front momentum. -/
theorem lineMomentum_lf_of (R : MomentumRouting Γ) (q : LC) (h : Fin Γ.g.nH) (ℓ : LoopMomenta Γ)
    (L : FullLoop Γ) (hp : ∀ j, (L j).plus = (ℓ j).1) (ht : ∀ j, (L j).perp = (ℓ j).2) :
    ((lineMomentum R q h L).plus, (lineMomentum R q h L).perp) = lfMom R q h ℓ := by
  simp [lfMom, lineMomentum, lcAdd, zlin, lcZsmul, fullOf, hp, ht]

/-- **[R.15a.3.E.h2r1c]** Integral over functions on a one-point type. -/
theorem integral_fun_unique {ι : Type*} [Fintype ι] [Unique ι] (G : (ι → ℝ) → ℂ) :
    ∫ m, G m = ∫ x : ℝ, G (fun _ => x) := by
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  refine (integral_congr_ae (ae_of_all _ fun m => ?_)).trans
    ((volume_preserving_funUnique ι ℝ).integral_comp' (fun x => G (fun _ => x)))
  exact congrArg G (funext fun i => congrArg m (Subsingleton.elim i default))

/-- **[R.15a.3.E.h2r2] One cut line on one of two loops** ([R.15a.3.E.h2o11], [R.15a.3.E.h2o12]
made explicit): if the cut line `c` is `±` loop `j0` and the target leg `d` is `±` the other loop
`j1`, the value at fixed light-front variables is the cut factor times a one-dimensional minus
integral; at the solved momenta the cut line is on shell and `d` has minus component
`s' m + const`. -/
theorem oneCut_two_facts (k : Kin nf) (ρ : MomentumRouting Γ) (hL : Γ.g.loops = 2)
    (c d : Fin Γ.g.nH) (hc : cutReps (Γ := Γ) = [c]) (hfe : ∀ h, (Γ.g.field h == .eikonal) = false)
    (hTd : Γ.g.kind (Γ.g.vtx d) = .target) (j0 j1 : Fin Γ.g.loops) (hj : j0 ≠ j1) (s s' : ℤ)
    (hs : s = 1 ∨ s = -1) (hs' : s' = 1 ∨ s' = -1)
    (hcj : ∀ j, ρ.loopCoeff c j = if j = j0 then s else 0)
    (hdj : ∀ j, ρ.loopCoeff d j = if j = j1 then s' else 0) (η : ℝ) (ε : ℂ) :
    (∀ ℓ, termEvalDAt (Term.base k ρ) false 0 0 ℓ η ε =
      ((2 * Real.pi : ℂ) ^ (4 * Γ.g.loops))⁻¹ *
        (LF.cutFactor (lineMomentum ρ k.q c (fullOf ℓ 0)).plus : ℂ) *
        ∫ x : ℝ, preIntegrandD (Term.base k ρ)
          ⟨0, assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x), 0, true⟩ η (4 - 2 * ε)) ∧
    (∀ ℓ (x : ℝ) h,
      ((lineMomentum ρ k.q h (assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x))).plus,
        (lineMomentum ρ k.q h (assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x))).perp) =
        lfMom ρ k.q h ℓ) ∧
    (∀ ℓ (x : ℝ), (lineMomentum ρ k.q c (assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x))).minus =
        LF.onShellMinus (lfMom ρ k.q c ℓ).1 (lfMom ρ k.q c ℓ).2) ∧
    (∀ ℓ (x : ℝ), (lineMomentum ρ k.q d (assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x))).minus =
        s' * x + ρ.qCoeff d * k.q.minus) := by
  have hall : ∀ j, j = j0 ∨ j = j1 := two_cover hL hj
  have hne0 : ρ.loopCoeff c j0 ≠ 0 := by rw [hcj, if_pos rfl]; omega
  have hR : (ρ.loopCoeff c j0 : ℝ) ≠ 0 := by exact_mod_cast hne0
  have hsl : solveLoops (Term.base k ρ) = [j0] :=
    solveLoops_eq_of_oneCut' _ c j0 hc hne0 (fun j h => (hcj j).trans (if_neg h))
      (by simp [eikCoord, hfe])
  have ha : ρ.loopCoeff c j0 = 1 ∨ ρ.loopCoeff c j0 = -1 := by rw [hcj, if_pos rfl]; exact hs
  have hv : ∀ j, virtFree (Term.base k ρ) j = false := by
    intro j
    have hj1 : j.1 = j1 := (hall j.1).resolve_left (freeLoopEquivNe _ hsl j).2
    have hd : ρ.loopCoeff d j.1 ≠ 0 := by rw [hdj, if_pos hj1]; omega
    have ht : tgtLoop (Term.base k ρ) j.1 = true := by
      simp only [tgtLoop, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
        beq_iff_eq, bne_iff_ne, ne_eq]
      exact ⟨d, hTd, hd⟩
    simp [virtFree, ht]
  let : Unique {j : Fin Γ.g.loops // j ≠ j0} :=
    { default := ⟨j1, Ne.symm hj⟩
      uniq := fun x => Subtype.ext ((hall x.1).resolve_left x.2) }
  have hasm : ∀ ℓ (x : ℝ), assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x) = fun j => if j = j0 then
      (⟨(ℓ j).1, (LF.onShellMinus (lineMomentum ρ k.q c (freeFull ℓ j0 fun _ => x)).plus
          (lineMomentum ρ k.q c (freeFull ℓ j0 fun _ => x)).perp -
        (lineMomentum ρ k.q c (freeFull ℓ j0 fun _ => x)).minus) / (ρ.loopCoeff c j0 : ℝ),
        (ℓ j).2⟩ : LC)
      else freeFull ℓ j0 (fun _ => x) j :=
    fun ℓ x => assembleD_freeLoopEquivNe _ c j0 hsl hc hne0 ℓ fun _ => x
  have hpl : ∀ ℓ (x : ℝ) j, (assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x) j).plus = (ℓ j).1 := by
    intro ℓ x j
    rw [hasm]
    dsimp only
    split_ifs <;> rfl
  have hpe : ∀ ℓ (x : ℝ) j, (assembleD (Term.base k ρ) 0 0 ℓ (fun _ => x) j).perp = (ℓ j).2 := by
    intro ℓ x j
    rw [hasm]
    dsimp only
    split_ifs <;> rfl
  have hff : ∀ ℓ (x : ℝ), ((lineMomentum ρ k.q c (freeFull ℓ j0 fun _ => x)).plus,
      (lineMomentum ρ k.q c (freeFull ℓ j0 fun _ => x)).perp) = lfMom ρ k.q c ℓ :=
    fun ℓ x => lineMomentum_lf_of ρ k.q c ℓ _ (fun j => rfl) (fun j => rfl)
  have hM : ∀ ℓ (x : ℝ), (lineMomentum ρ k.q c (freeFull ℓ j0 fun _ => x)).minus =
      ρ.qCoeff c * k.q.minus := by
    intro ℓ x
    rw [lineMomentum_minus', Finset.sum_eq_zero fun j _ => ?_, zero_add]
    by_cases hj' : j = j0 <;> simp [hcj, freeFull, hj']
  refine ⟨fun ℓ => ?_, fun ℓ x h => lineMomentum_lf_of ρ k.q h ℓ _ (hpl ℓ x) (hpe ℓ x),
    fun ℓ x => ?_, fun ℓ x => ?_⟩
  · rw [termEvalDAt_base_of_oneCut_free k ρ c j0 hsl hc ha hv]
    refine congrArg (fun z : ℂ => (_ : ℂ) * z) ?_
    exact integral_fun_unique (fun m => preIntegrandD (Term.base k ρ)
      ⟨0, assembleD (Term.base k ρ) 0 0 ℓ (fun y => m (freeLoopEquivNe _ hsl y)), 0, true⟩ η
      (4 - 2 * ε))
  · rw [lineMomentum_minus',
      Fintype.sum_eq_single j0 (fun j hj' => by rw [hcj, if_neg hj']; simp), hasm, ← hff ℓ x]
    dsimp only
    rw [if_pos rfl, hM ℓ x]
    field_simp
    ring
  · rw [lineMomentum_minus',
      Fintype.sum_eq_single j1 (fun j hj' => by rw [hdj, if_neg hj']; simp), hdj, if_pos rfl, hasm]
    simp [Ne.symm hj, freeFull]

/-- **[R.15a.3.E.h2r3] Coordinate lines in a signed-unit table:** if every half-edge is `±` one of
the lines `cl` (plus a multiple of `q`), the coordinate line of loop `j` makes some line `cl i`
equal to `±` loop `j`. -/
theorem coord_signed (ρ : MomentumRouting Γ) (cl : Fin 2 → Fin Γ.g.nH)
    (a : Fin Γ.g.nH → Fin 2 → ℤ)
    (hco : ∀ h j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j)
    (ha : ∀ h, ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ i', a h i' = if i' = i then p else 0)
    (j : Fin Γ.g.loops) :
    ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ j', ρ.loopCoeff (cl i) j' = if j' = j then p else 0 := by
  obtain ⟨i, p, hp, hpi⟩ := ha (ρ.coord j)
  refine ⟨i, p, hp, fun j' => ?_⟩
  have e := hco (ρ.coord j) j'
  simp only [hpi, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at e
  rw [ρ.coord_loop, Pi.single_apply] at e
  rcases hp with rfl | rfl <;> split_ifs at e ⊢ <;> linarith

/-- **[R.15a.3.E.h2r4] Signed permutation:** with two loops and a signed-unit table, for every
routing the lines `cl i0`, `cl i1` are `±` two distinct loops. -/
theorem signed_two (ρ : MomentumRouting Γ) (hL : Γ.g.loops = 2) (cl : Fin 2 → Fin Γ.g.nH)
    (a : Fin Γ.g.nH → Fin 2 → ℤ)
    (hco : ∀ h j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j)
    (ha : ∀ h, ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ i', a h i' = if i' = i then p else 0)
    (i0 i1 : Fin 2) (h01 : i0 ≠ i1) :
    ∃ j0 j1 : Fin Γ.g.loops, j0 ≠ j1 ∧ ∃ s s' : ℤ, (s = 1 ∨ s = -1) ∧ (s' = 1 ∨ s' = -1) ∧
      (∀ j, ρ.loopCoeff (cl i0) j = if j = j0 then s else 0) ∧
      (∀ j, ρ.loopCoeff (cl i1) j = if j = j1 then s' else 0) := by
  let jA : Fin Γ.g.loops := ⟨0, by omega⟩
  let jB : Fin Γ.g.loops := ⟨1, by omega⟩
  have hAB : jA ≠ jB := fun h => by simp [jA, jB, Fin.ext_iff] at h
  obtain ⟨iA, pA, hpA, hA⟩ := coord_signed ρ cl a hco ha jA
  obtain ⟨iB, pB, hpB, hB⟩ := coord_signed ρ cl a hco ha jB
  have hne : iA ≠ iB := by
    rintro rfl
    have := (hA jA).symm.trans (hB jA)
    rw [if_pos rfl, if_neg hAB] at this
    omega
  have two : ∀ i j : Fin 2, i ≠ j → ∀ x : Fin 2, x = i ∨ x = j := by decide
  rcases two iA iB hne i0 with h0 | h0
  · have h1 : i1 = iB := (two iA iB hne i1).resolve_left fun h => h01 (h0.trans h.symm)
    subst h0 h1
    exact ⟨jA, jB, hAB, pA, pB, hpA, hpB, hA, hB⟩
  · have h1 : i1 = iA := (two iA iB hne i1).resolve_right fun h => h01 (h0.trans h.symm)
    subst h0 h1
    exact ⟨jB, jA, Ne.symm hAB, pB, pA, hpB, hpA, hB, hA⟩

/-- **[R.15a.3.E.h2r5] Change of base line:** combination data over lines `cl` give combination
data over `cl'`, where `cl' i0 = c = σ · cl i0 + b c · q` (`σ = ±1`) and `cl' i1 = cl i1`. -/
theorem comb_rebase (cl cl' : Fin 2 → Fin Γ.g.nH) (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h)
    (i0 i1 : Fin 2) (h01 : i0 ≠ i1) (c : Fin Γ.g.nH) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hac : ∀ i, a c i = if i = i0 then σ else 0) (hcl0 : cl' i0 = c) (hcl1 : cl' i1 = cl i1) :
    ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j =
        ∑ i, (if i = i0 then σ * a h i else a h i) * ρ.loopCoeff (cl' i) j) ∧
      ρ.qCoeff h = ∑ i, (if i = i0 then σ * a h i else a h i) * ρ.qCoeff (cl' i) +
        (b h - σ * a h i0 * b c) := by
  have two : ∀ f : Fin 2 → ℤ, ∑ i, f i = f i0 + f i1 := by
    intro f
    have : ∀ i j : Fin 2, i ≠ j → ∀ f : Fin 2 → ℤ, ∑ i, f i = f i + f j := by
      intro i j h f; fin_cases i <;> fin_cases j <;> simp_all [Fin.sum_univ_two, add_comm]
    exact this i0 i1 h01 f
  have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> rfl
  have e0 := hac i0
  have e1 := hac i1
  rw [if_pos rfl] at e0
  rw [if_neg h01.symm] at e1
  intro ρ h
  obtain ⟨hl, hq⟩ := hco ρ h
  obtain ⟨hcl, hcq⟩ := hco ρ c
  refine ⟨fun j => ?_, ?_⟩
  · have h1 := hl j
    have h2 := hcl j
    rw [two] at h1 h2 ⊢
    rw [e0, e1] at h2
    rw [if_pos rfl, if_neg h01.symm, hcl0, hcl1]
    linear_combination h1 - σ * a h i0 * h2 - a h i0 * ρ.loopCoeff (cl i0) j * hσ2
  · rw [two] at hq hcq ⊢
    rw [e0, e1] at hcq
    rw [if_pos rfl, if_neg h01.symm, hcl0, hcl1]
    linear_combination hq - σ * a h i0 * hcq - a h i0 * ρ.qCoeff (cl i0) * hσ2

/-- **[R.15a.3.E.h2r6] Routing independence of [GE.E29] integrals with one cut line on one of two
loops**: lines `cl = (c, d)` (cut line, target leg), routing-independent combination data over
`cl` with one entry `±1` per row. -/
theorem integral_termEvalDAt_eq_oneCut_two (k : Kin nf) (R R' : MomentumRouting Γ)
    (hL : Γ.g.loops = 2) (cl : Fin 2 → Fin Γ.g.nH) (i0 i1 : Fin 2) (h01 : i0 ≠ i1)
    (hc : cutReps (Γ := Γ) = [cl i0]) (hfe : ∀ h, (Γ.g.field h == .eikonal) = false)
    (hgg : ∀ v, Γ.g.kind v ≠ .ggg)
    (hTd : Γ.g.kind (Γ.g.vtx (cl i1)) = .target)
    (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h)
    (ha : ∀ h, ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ i', a h i' = if i' = i then p else 0)
    (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε := by
  have two : ∀ x : Fin 2, x = i0 ∨ x = i1 := by
    have : ∀ i j : Fin 2, i ≠ j → ∀ x : Fin 2, x = i ∨ x = j := by decide
    exact this i0 i1 h01
  have e : ∀ f : Fin 2 → ℤ, ∑ i : Fin Γ.g.loops, f (Fin.cast hL i) = ∑ i, f i := fun f =>
    Fintype.sum_equiv (finCongr hL) _ _ fun i => rfl
  let clL : Fin Γ.g.loops → Fin Γ.g.nH := fun i => cl (Fin.cast hL i)
  let aL : Fin Γ.g.nH → Fin Γ.g.loops → ℤ := fun h i => a h (Fin.cast hL i)
  have hcoL : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, aL h i * ρ.loopCoeff (clL i) j) ∧
      ρ.qCoeff h = ∑ i, aL h i * ρ.qCoeff (clL i) + b h := fun ρ h =>
    ⟨fun j => ((hco ρ h).1 j).trans (e fun i => a h i * ρ.loopCoeff (cl i) j).symm,
      ((hco ρ h).2).trans (congrArg (· + b h) (e fun i => a h i * ρ.qCoeff (cl i)).symm)⟩
  have hC := abs_det_eq_one_of_comb R clL aL fun h => (hcoL R h).1
  have hC' := abs_det_eq_one_of_comb R' clL aL fun h => (hcoL R' h).1
  obtain ⟨j0, j1, hj, s, s1, hs, hs1, hcj, hdj⟩ :=
    signed_two R hL cl a (fun h => (hco R h).1) ha i0 i1 h01
  obtain ⟨j0', j1', hj', s', s2, hs', hs2, hcj', hdj'⟩ :=
    signed_two R' hL cl a (fun h => (hco R' h).1) ha i0 i1 h01
  obtain ⟨hv1, hlf1, hc1, hd1⟩ :=
    oneCut_two_facts k R hL (cl i0) (cl i1) hc hfe hTd j0 j1 hj s s1 hs hs1 hcj hdj η ε
  obtain ⟨hv2, hlf2, hc2, hd2⟩ :=
    oneCut_two_facts k R' hL (cl i0) (cl i1) hc hfe hTd j0' j1' hj' s' s2 hs' hs2 hcj' hdj' η ε
  refine integral_eq_of_lfMom_eq_unimodular R R' k.q clL clL hC hC' _ _ fun ℓ ℓ' h => ?_
  have hm : ∀ i, lfMom R k.q (cl i) ℓ = lfMom R' k.q (cl i) ℓ' := fun i =>
    h (Fin.cast hL.symm i)
  have hcf : (lineMomentum R k.q (cl i0) (fullOf ℓ 0)).plus =
      (lineMomentum R' k.q (cl i0) (fullOf ℓ' 0)).plus := congrArg Prod.fst (hm i0)
  rw [hv1, hv2, hcf]
  refine congrArg (fun z : ℂ => (_ : ℂ) * z) ?_
  have hshift : ∀ (G : ℝ → ℂ) (κ w : ℝ), |κ⁻¹| = 1 → ∫ x, G (κ * x + w) = ∫ y, G y := by
    intro G κ w hk
    have h1 := Measure.integral_comp_mul_left (fun y => G (y + w)) κ
    rw [hk, one_smul, integral_add_right_eq_self G w] at h1
    exact h1
  have hκ : |((s2 : ℝ) * s1)⁻¹| = 1 := by
    rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> norm_num
  refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans
    (hshift (fun y => preIntegrandD (Term.base k R')
      ⟨0, assembleD (Term.base k R') 0 0 ℓ' (fun _ => y), 0, true⟩ η (4 - 2 * ε))
      ((s2 : ℝ) * s1) (s2 * (((R.qCoeff (cl i1) : ℝ) - R'.qCoeff (cl i1)) * k.q.minus)) hκ)
  refine preIntegrandD_base_route k R R' _ _ 0 true η _
    (lineMomentum_congr_comb R R' k.q clL aL b hcoL _ _ fun i => ?_) hgg
  show lineMomentum R k.q (cl (Fin.cast hL i)) _ = lineMomentum R' k.q (cl (Fin.cast hL i)) _
  rcases two (Fin.cast hL i) with e' | e' <;> rw [e']
  · refine lc_ext' (congrArg Prod.fst ((hlf1 ℓ x _).trans ((hm i0).trans (hlf2 ℓ' _ _).symm)))
      ?_ (congrArg Prod.snd ((hlf1 ℓ x _).trans ((hm i0).trans (hlf2 ℓ' _ _).symm)))
    rw [hc1, hc2, hm i0]
  · refine lc_ext' (congrArg Prod.fst ((hlf1 ℓ x _).trans ((hm i1).trans (hlf2 ℓ' _ _).symm)))
      ?_ (congrArg Prod.snd ((hlf1 ℓ x _).trans ((hm i1).trans (hlf2 ℓ' _ _).symm)))
    rw [hd1, hd2]
    rcases hs2 with rfl | rfl <;> push_cast <;> ring

/-- **[R.15a.3.E.h2r7]** A two-entry row with one entry `±1` and the other `0` is a signed unit
row (the form used by [R.15a.3.E.h2r6]; decidable on a concrete table). -/
theorem signedUnit_of_two (v : Fin 2 → ℤ)
    (hv : (v 0 = 0 ∧ (v 1 = 1 ∨ v 1 = -1)) ∨ ((v 0 = 1 ∨ v 0 = -1) ∧ v 1 = 0)) :
    ∃ i, ∃ p : ℤ, (p = 1 ∨ p = -1) ∧ ∀ i', v i' = if i' = i then p else 0 := by
  rcases hv with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨1, v 1, h1, fun i' => by fin_cases i' <;> simp [h0]⟩
  · exact ⟨0, v 0, h0, fun i' => by fin_cases i' <;> simp [h1]⟩

/-- **[R.15a.3.E.h2r8] [R.15a.3.E.h2r6] from combination data over other lines**: the cut line
`c = σ · cl i0 + b c · q` replaces `cl i0` ([R.15a.3.E.h2r5]); the table condition is checked on
the original table. -/
theorem integral_termEvalDAt_eq_oneCut_two_of_comb (k : Kin nf) (R R' : MomentumRouting Γ)
    (hL : Γ.g.loops = 2) (cl cl' : Fin 2 → Fin Γ.g.nH) (i0 i1 : Fin 2) (h01 : i0 ≠ i1)
    (c : Fin Γ.g.nH) (hc : cutReps (Γ := Γ) = [c]) (hfe : ∀ h, (Γ.g.field h == .eikonal) = false)
    (hgg : ∀ v, Γ.g.kind v ≠ .ggg)
    (hTd : Γ.g.kind (Γ.g.vtx (cl i1)) = .target)
    (a : Fin Γ.g.nH → Fin 2 → ℤ) (b : Fin Γ.g.nH → ℤ)
    (hco : ∀ (ρ : MomentumRouting Γ) h,
      (∀ j, ρ.loopCoeff h j = ∑ i, a h i * ρ.loopCoeff (cl i) j) ∧
      ρ.qCoeff h = ∑ i, a h i * ρ.qCoeff (cl i) + b h)
    (ha : ∀ h, (a h 0 = 0 ∧ (a h 1 = 1 ∨ a h 1 = -1)) ∨ ((a h 0 = 1 ∨ a h 0 = -1) ∧ a h 1 = 0))
    (σ : ℤ) (hσ : σ = 1 ∨ σ = -1) (hac : ∀ i, a c i = if i = i0 then σ else 0)
    (hcl0 : cl' i0 = c) (hcl1 : cl' i1 = cl i1) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε := by
  refine integral_termEvalDAt_eq_oneCut_two k R R' hL cl' i0 i1 h01 (hcl0 ▸ hc) hfe hgg
    (hcl1 ▸ hTd) _ _ (comb_rebase cl cl' a b hco i0 i1 h01 c σ hσ hac hcl0 hcl1) (fun h => ?_) η ε
  obtain ⟨i, p, hp, hpi⟩ := signedUnit_of_two (a h) (ha h)
  refine ⟨i, if i = i0 then σ * p else p, ?_, fun i' => ?_⟩
  · split_ifs <;> rcases hσ with rfl | rfl <;> rcases hp with rfl | rfl <;> simp
  · rw [hpi i']
    by_cases h1 : i' = i <;> by_cases h2 : i' = i0 <;> by_cases h3 : i = i0 <;> simp_all

end DISFact.GE

namespace DISFact

open GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2r9a] Routing independence of the [GE.E29] integral of `catEarsCtQuarkLeftCut`**
([R.15a.3.E.h2r8] with [R.15a.3.E.h2q10a]; cut line `5`). -/
theorem integral_termEvalDAt_catEarsCtQuarkLeftCut_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkLeftCut f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_oneCut_two_of_comb k R R' (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) ![5, 2] 0 1 (by decide) (5 : Fin 10) (comb_catEarsCtQuarkLeftCut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl)
    (fun v => by fin_cases v <;> simp) rfl catEarsCombAL catEarsCombBL
    (comb_catEarsCtQuarkLeftCut f g).2 (fun h : Fin 10 => by revert h; decide) (-1) (Or.inr rfl) (by decide) rfl rfl η ε

/-- **[R.15a.3.E.h2r9b] Routing independence of the [GE.E29] integral of `catEarsCtQuarkLeft'Cut`**
([R.15a.3.E.h2r8] with [R.15a.3.E.h2q10b]; cut line `4`). -/
theorem integral_termEvalDAt_catEarsCtQuarkLeft'Cut_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkLeft'Cut f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_oneCut_two_of_comb k R R' (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) ![4, 2] 0 1 (by decide) (4 : Fin 10) (comb_catEarsCtQuarkLeft'Cut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl)
    (fun v => by fin_cases v <;> simp) rfl catEarsCombAL catEarsCombBL'
    (comb_catEarsCtQuarkLeft'Cut f g).2 (fun h : Fin 10 => by revert h; decide) (1) (Or.inl rfl) (by decide) rfl rfl η ε

/-- **[R.15a.3.E.h2r9c] Routing independence of the [GE.E29] integral of `catEarsCtQuarkRightCut`**
([R.15a.3.E.h2r8] with [R.15a.3.E.h2q10c]; cut line `8`). -/
theorem integral_termEvalDAt_catEarsCtQuarkRightCut_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkRightCut f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_oneCut_two_of_comb k R R' (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) ![0, 8] 1 0 (by decide) (8 : Fin 10) (comb_catEarsCtQuarkRightCut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl)
    (fun v => by fin_cases v <;> simp) rfl catEarsCombAR catEarsCombBL
    (comb_catEarsCtQuarkRightCut f g).2 (fun h : Fin 10 => by revert h; decide) (1) (Or.inl rfl) (by decide) rfl rfl η ε

/-- **[R.15a.3.E.h2r9d] Routing independence of the [GE.E29] integral of `catEarsCtQuarkRight'Cut`**
([R.15a.3.E.h2r8] with [R.15a.3.E.h2q10d]; cut line `9`). -/
theorem integral_termEvalDAt_catEarsCtQuarkRight'Cut_eq (f g : Fin nf) (k : Kin nf)
    (R R' : MomentumRouting (catEarsCtQuarkRight'Cut f g)) (η : ℝ) (ε : ℂ) :
    ∫ ℓ, termEvalDAt (Term.base k R) false 0 0 ℓ η ε =
      ∫ ℓ, termEvalDAt (Term.base k R') false 0 0 ℓ η ε :=
  integral_termEvalDAt_eq_oneCut_two_of_comb k R R' (by simp [FGraph.loops])
    (![0, 2] : Fin 2 → Fin 10) ![0, 9] 1 0 (by decide) (9 : Fin 10) (comb_catEarsCtQuarkRight'Cut f g).1
    (fun h : Fin 10 => by fin_cases h <;> rfl)
    (fun v => by fin_cases v <;> simp) rfl catEarsCombAR catEarsCombBR'
    (comb_catEarsCtQuarkRight'Cut f g).2 (fun h : Fin 10 => by revert h; decide) (-1) (Or.inr rfl) (by decide) rfl rfl η ε

end DISFact
