import DISFact.Assembly.UVCatEarsSplitR2Relabel
import Mathlib.LinearAlgebra.Lagrange

/-!
# [R.15a.3.E.h2y13aj]–[R.15a.3.E.h2y13ao] N1c-poly, uniform form (B67)

[R.15a.3.E.h2y13ah] writes the N1 pre-integrand as `∑ⱼ splitCoeff t j ε · cⱼ` with `N` and `cⱼ`
existential, chosen for each hard split. Here the degree bound `18 |hs|` of [R.15a.3.E.h2y13l] is
kept, so one `N` serves all hard splits, and the coefficients are named: a polynomial of degree at
most `N` is recovered from its values at the `N + 1` nodes `d = 5, …, N + 5` ([R.15a.3.E.h2y13ak],
Lagrange), so `cⱼ(H, η)` is the fixed linear combination `∑ᵢ (part j.1 at d = i + 5) · Lᵢⱼ` of the
`−g` and `P P` parts [R.15a.3.E.h2y13am] of the evaluator [GE.E26b]. The weights `Lᵢⱼ` are numbers;
all dependence on `(H, η)`, hence on `(z, σ, tt, φ)`, is that of the evaluator at the integer
dimensions `d ≥ 5`. Measurability in `(z, tt, φ)` and limits `η → 0⁺` pass to `cⱼ` node by node.
-/

namespace DISFact.GE

open Polynomial Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### [R.15a.3.E.h2y13aj] Polynomials of bounded degree on a set -/

/-- **[R.15a.3.E.h2y13aj]** `f` agrees on `S` with a polynomial of degree at most `N`. -/
def PolyOnDeg (N : ℕ) (S : Set ℂ) (f : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ d ∈ S, f d = p.eval d

namespace PolyOnDeg

variable {S : Set ℂ} {N M : ℕ}

/-- **[R.15a.3.E.h2y13aj]** -/
theorem mono {f : ℂ → ℂ} (hf : PolyOnDeg N S f) (h : N ≤ M) : PolyOnDeg M S f := by
  obtain ⟨p, hp, h'⟩ := hf
  exact ⟨p, hp.trans h, h'⟩

/-- **[R.15a.3.E.h2y13aj]** -/
theorem const (c : ℂ) : PolyOnDeg N S fun _ => c := ⟨C c, by simp, fun _ _ => by simp⟩

/-- **[R.15a.3.E.h2y13aj]** -/
theorem const_mul (c : ℂ) {f : ℂ → ℂ} (hf : PolyOnDeg N S f) :
    PolyOnDeg N S fun d => c * f d := by
  obtain ⟨p, hp, h⟩ := hf
  exact ⟨C c * p, (natDegree_C_mul_le c p).trans hp, fun d hd => by simp [h d hd]⟩

/-- **[R.15a.3.E.h2y13aj]** -/
theorem mul {f g : ℂ → ℂ} (hf : PolyOnDeg N S f) (hg : PolyOnDeg M S g) :
    PolyOnDeg (N + M) S fun d => f d * g d := by
  obtain ⟨p, hp, h⟩ := hf
  obtain ⟨q, hq, h'⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (add_le_add hp hq), fun d hd => by
    simp only [eval_mul, h d hd, h' d hd]⟩

/-- **[R.15a.3.E.h2y13aj]** -/
theorem sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i, PolyOnDeg N S (f i)) :
    PolyOnDeg N S fun d => ∑ i ∈ s, f i d := by
  choose p hp h using hf
  exact ⟨∑ i ∈ s, p i, natDegree_sum_le_of_forall_le s p fun i _ => hp i, fun d hd => by
    simp only [eval_finsetSum]; exact Finset.sum_congr rfl fun i _ => h i d hd⟩

/-- **[R.15a.3.E.h2y13aj]** Degrees add along a product over a list. -/
theorem list_prod {ι : Type*} (l : List ι) (n : ι → ℕ) {f : ι → ℂ → ℂ}
    (hf : ∀ i ∈ l, PolyOnDeg (n i) S (f i)) :
    PolyOnDeg (l.map n).sum S fun d => (l.map fun i => f i d).prod := by
  induction l with
  | nil => exact ⟨1, by simp, fun d _ => by simp⟩
  | cons a l ih =>
    simpa only [List.map_cons, List.prod_cons, List.sum_cons] using
      (hf a (by simp)).mul (ih fun i hi => hf i (by simp [hi]))

/-- **[R.15a.3.E.h2y13aj]** A degree bound off one point extends to any set on which the function
is polynomial: two polynomials that agree off a point are equal. -/
theorem of_polyOn {f : ℂ → ℂ} {a : ℂ} (h : PolyOnDeg N {d | d ≠ a} f) (h' : PolyOn S f)
    (hS : {d | d ≠ a} ⊆ S) : PolyOnDeg N S f := by
  obtain ⟨p, hp, h1⟩ := h
  obtain ⟨q, h2⟩ := h'
  have hinf : ({d : ℂ | d ≠ a}).Infinite := (Set.finite_singleton a).infinite_compl
  have e : p = q := Polynomial.eq_of_infinite_eval_eq p q (hinf.mono fun d hd =>
    show p.eval d = q.eval d from (h1 d hd).symm.trans (h2 d (hS hd)))
  exact ⟨p, hp, fun d hd => e ▸ h2 d hd⟩

end PolyOnDeg

/-! ### [R.15a.3.E.h2y13ak] Coefficients from the values at `d = 5, …, N + 5` -/

/-- **[R.15a.3.E.h2y13ak]** The weight of the node `d = i + 5` in the coefficient of `d^k`: the
`k`-th coefficient of the Lagrange basis polynomial of the nodes `5, …, N + 5`. A number, free of
all kinematics. -/
noncomputable def nodeWeight (N i k : ℕ) : ℂ :=
  (Lagrange.basis (Finset.range (N + 1)) (fun i : ℕ => ((i + 5 : ℕ) : ℂ)) i).coeff k

/-- **[R.15a.3.E.h2y13ak]** The coefficient of `d^k` read off the values of `f` at the nodes. -/
noncomputable def nodeCoeff (N : ℕ) (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (N + 1), f ((i + 5 : ℕ) : ℂ) * nodeWeight N i k

/-- **[R.15a.3.E.h2y13ak]** A function that is polynomial of degree at most `N` on a set containing
every `d ≠ 4` is there `∑_{k ≤ N} d^k · nodeCoeff N f k`. -/
theorem PolyOnDeg.eq_sum_nodeCoeff {N : ℕ} {S : Set ℂ} {f : ℂ → ℂ} (hf : PolyOnDeg N S f)
    (hS : {d | d ≠ 4} ⊆ S) {d : ℂ} (hd : d ∈ S) :
    f d = ∑ k ∈ Finset.range (N + 1), d ^ k * nodeCoeff N f k := by
  obtain ⟨p, hp, h⟩ := hf
  have hnode : ∀ i : ℕ, ((i + 5 : ℕ) : ℂ) ∈ S := fun i => hS (by
    change ((i + 5 : ℕ) : ℂ) ≠ 4
    exact_mod_cast (by omega : i + 5 ≠ 4))
  have hinj : Set.InjOn (fun i : ℕ => ((i + 5 : ℕ) : ℂ)) (Finset.range (N + 1)) :=
    fun i _ j _ hij => by
      have h' : ((i + 5 : ℕ) : ℂ) = ((j + 5 : ℕ) : ℂ) := hij
      have : i + 5 = j + 5 := by exact_mod_cast h'
      omega
  have hp' : p = Lagrange.interpolate (Finset.range (N + 1)) (fun i : ℕ => ((i + 5 : ℕ) : ℂ))
      fun i => p.eval ((i + 5 : ℕ) : ℂ) :=
    Lagrange.eq_interpolate hinj (by
      rw [Finset.card_range]
      exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self N))
  have hc : ∀ k, p.coeff k = nodeCoeff N f k := fun k => by
    conv_lhs => rw [hp']
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, nodeCoeff, nodeWeight]
    exact Finset.sum_congr rfl fun i _ => by rw [h _ (hnode i)]
  rw [h d hd, eval_eq_sum_range' (n := N + 1) (by omega)]
  exact Finset.sum_congr rfl fun k _ => by rw [hc, mul_comm]

/-- **[R.15a.3.E.h2y13ak]** Measurability of the coefficients from that of the values at the
nodes. -/
theorem measurable_nodeCoeff {α : Type*} [MeasurableSpace α] (N : ℕ) {f : α → ℂ → ℂ}
    (hf : ∀ i : ℕ, Measurable fun x => f x ((i + 5 : ℕ) : ℂ)) (k : ℕ) :
    Measurable fun x => nodeCoeff N (f x) k :=
  Finset.measurable_sum _ fun i _ => (hf i).mul_const _

/-- **[R.15a.3.E.h2y13ak]** Limits of the coefficients from those of the values at the nodes. -/
theorem tendsto_nodeCoeff {α : Type*} {l : Filter α} (N : ℕ) {f : α → ℂ → ℂ} {g : ℂ → ℂ}
    (hf : ∀ i : ℕ, Filter.Tendsto (fun x => f x ((i + 5 : ℕ) : ℂ)) l (nhds (g ((i + 5 : ℕ) : ℂ))))
    (k : ℕ) : Filter.Tendsto (fun x => nodeCoeff N (f x) k) l (nhds (nodeCoeff N g k)) :=
  tendsto_finsetSum _ fun i _ => (hf i).mul_const _

/-- **[R.15a.3.E.h2y13ak]** Bounds of the coefficients from those of the values at the nodes. -/
theorem norm_nodeCoeff_sub_le (N : ℕ) {f g : ℂ → ℂ} {B : ℝ}
    (h : ∀ i ∈ Finset.range (N + 1), ‖f ((i + 5 : ℕ) : ℂ) - g ((i + 5 : ℕ) : ℂ)‖ ≤ B) (k : ℕ) :
    ‖nodeCoeff N f k - nodeCoeff N g k‖ ≤
      B * ∑ i ∈ Finset.range (N + 1), ‖nodeWeight N i k‖ := by
  unfold nodeCoeff
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← sub_mul, norm_mul]
  exact mul_le_mul_of_nonneg_right (h i hi) (norm_nonneg _)

/-! ### [R.15a.3.E.h2y13al] The degree bound for flat lines and chain matrices -/

/-- **[R.15a.3.E.h2y13al]** [R.15a.3.E.h2y13w] with the degree bound of [R.15a.3.E.h2y13l]: every
entry of `flatMatD` is polynomial of degree at most `N`, a bound on the word lengths. -/
theorem polyOnDeg_flatMatD (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ))) {N : ℕ} (hN : ∀ s ∈ ts, s.2.length ≤ N)
    (hlab : ∀ s ∈ ts, s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
      ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) (i j : Fin 4) :
    PolyOnDeg N {d | d ≠ 4 ∨ H.lsq = 0} fun d => flatMatD H d ts i j := by
  refine PolyOnDeg.of_polyOn (a := 4) ?_ ?_ fun d hd => Or.inl hd
  · obtain ⟨W₀, W₂, hW, hd⟩ := flatMatD_eq_poly_r2 H hx ts fun s hs h0 h2 => by
      obtain ⟨ℓs, hnd, hc⟩ := hlab s hs h0 h2
      exact ⟨ℓs, hnd, hc, length_of_paired_lt_two s.2 ℓs hnd hc h2⟩
    have hdeg : ∀ s ∈ W₀ ++ W₂, (s.1 : ℂ[X]).natDegree ≤ N := fun s hs => by
      obtain ⟨u, hu, h⟩ := hW s hs
      exact h.trans (hN u hu)
    set M : PTerm (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ := fun s =>
      (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod with hM
    let A : ℕ → Matrix (Fin 4) (Fin 4) ℂ := fun k =>
      (W₀.map fun s => s.1.coeff k • M s).sum +
        (H.lsq : ℂ) • (W₂.map fun s => s.1.coeff k • M s).sum
    refine ⟨∑ k ∈ Finset.range (N + 1), C (A k i j) * X ^ k,
      natDegree_sum_le_of_forall_le _ _ fun k hk =>
        (natDegree_C_mul_X_pow_le _ _).trans (by simpa [Nat.lt_succ_iff] using hk),
      fun d hd4 => ?_⟩
    have e : flatMatD H d ts = ∑ k ∈ Finset.range (N + 1), d ^ k • A k := by
      rw [hd d hd4, list_sum_eval_smul M (fun s => s.1) _ d W₀ fun s hs =>
          hdeg s (List.mem_append_left _ hs),
        list_sum_eval_smul M (fun s => s.1) _ d W₂ fun s hs => hdeg s (List.mem_append_right _ hs),
        Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_add, smul_comm]
    simp only [e, eval_finsetSum, Matrix.sum_apply]
    exact Finset.sum_congr rfl fun k _ => by
      rw [eval_mul, eval_C, eval_pow, eval_X, Matrix.smul_apply, smul_eq_mul, mul_comm]
  · obtain ⟨N', A, hA⟩ := flatMatD_eq_poly_r2_lsq H hx ts hlab
    exact polyOn_entry hA i j

/-- **[R.15a.3.E.h2y13al]** The words of the flat line [R.15a.3.E.h2y13o] of one of several chains
have length at most `18 |hs|`, for every hard split (the bound of [R.15c.1.h105]). -/
theorem len_mdLine (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) :
    ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
        (mdLine t H η pm hs μT ρ), s.2.length ≤ 18 * hs.length := by
  intro s hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨ch, hch, hs'⟩ := hs'
  have hshort : ∀ e ∈ ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT),
      e.2.2.1.short ∧ e.2.2.2.short := by
    intro e he
    rw [List.mem_append] at he
    rcases he with he | he
    · rw [List.mem_sections] at hch
      have key : ∀ (f : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (L : List (List _)),
          List.Forall₂ (· ∈ ·) f L → e ∈ f → ∃ l ∈ L, e ∈ l := by
        intro f L hf
        induction hf with
        | nil => simp
        | cons hab _ ih =>
          intro he'
          rcases List.mem_cons.1 he' with rfl | he'
          · exact ⟨_, List.mem_cons_self .., hab⟩
          · obtain ⟨l, hl, hel⟩ := ih he'
            exact ⟨l, List.mem_cons_of_mem _ hl, hel⟩
      obtain ⟨l, hl, hel⟩ := key ch _ hch he
      simp only [List.mem_map] at hl
      obtain ⟨h, -, rfl⟩ := hl
      simp only [List.mem_map] at hel
      obtain ⟨x, hx, rfl⟩ := hel
      exact gluonTermsD_short t H η h x hx
    · simp only [List.mem_map] at he
      obtain ⟨h, -, rfl⟩ := he
      simp [tgtGluonEntry, GEnd.short]
  have hlen := len_chainLineD t H η pm hs _ hshort
  unfold mdLine at hs'
  rcases ρ with _ | r
  · exact hlen s hs'
  · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hs'
    simpa using hlen u hu

/-- **[R.15a.3.E.h2y13al]** Chain entries [GE.E24r] of [GE.E24q] `chainMatMD` with label-paired
words are polynomial in `d` of degree at most `18 |hs|`, off `d = 4` or at `l_reg² = 0`. -/
theorem polyOnDeg_chainEntryD (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4))
    (hlab : ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
        (mdLine t H η pm hs μT ρ),
      s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
        ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) (σ : Assign Γ) :
    PolyOnDeg (18 * hs.length) {d | d ≠ 4 ∨ H.lsq = 0} fun d =>
      chainEntryD (chainMatMD t H η d pm hs μT ρ) σ hs := by
  have h : ∀ i j, PolyOnDeg (18 * hs.length) {d | d ≠ 4 ∨ H.lsq = 0} fun d =>
      chainMatMD t H η d pm hs μT ρ i j := fun i j => by
    have := polyOnDeg_flatMatD H hx _ (len_mdLine t H η pm hs μT ρ) hlab i j
    unfold mdLine at this
    unfold chainMatMD
    rcases ρ with _ | r <;> exact this
  unfold chainEntryD
  rcases hs.head? with _ | h0
  · exact PolyOnDeg.const 0
  rcases hs.getLast? with _ | hk
  · exact PolyOnDeg.const 0
  exact h _ _

/-! ### [R.15a.3.E.h2y13am] The two parts of the several-chain pre-integrand, and the split -/

/-- **[R.15a.3.E.h2y13am]** The `−g` part (`b = false`) and the `P P` part (`b = true`) of
[GE.E26b] `preIntegrandMCD`, without the projector split [GE.E23b] `(a, b)`: labelling factor,
`1/(4π)`, loop sign, and the sum over the assignments of colour, target and chain entries. `0`
without several open chains. -/
noncomputable def mcdPart (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (b : Bool) (d : ℂ) : ℂ :=
  match openChains t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some hss, some vT =>
    (1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
          (if b then
            (hss.map fun hs => chainEntryD (chainMatMD t.factorTerm H η d .momenta hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) none) σ hs).prod
          else ∑ ρ : Fin 4, DiracModel4.η ρ *
            (hss.map fun hs => chainEntryD (chainMatMD t.factorTerm H η d .metric hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) (some ρ)) σ hs).prod)
  | _, _ => 0

/-- **[R.15a.3.E.h2y13am]** The explicit coefficients `cⱼ(H, η)`, `j = (b, k)`, of the N1
`ε`-split: the coefficient of `d^k` of the part `b` [R.15a.3.E.h2y13am], read off its values at
`d = 5, …, N + 5`. -/
noncomputable def mcdCoeff (t : Term Γ) (N : ℕ) (H : HardSplit Γ) (η : ℝ) (j : Bool × ℕ) : ℂ :=
  nodeCoeff N (mcdPart t H η j.1) j.2

private theorem alg_split' {ι : Type*} (a b K : ℂ) (s : Finset ι) (c X Y : ι → ℂ) :
    K * ∑ i ∈ s, c i * (-a * X i + b * Y i) =
      -a * (K * ∑ i ∈ s, c i * X i) + b * (K * ∑ i ∈ s, c i * Y i) := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **[R.15a.3.E.h2y13am]** `preIntegrandMCD = −a(d) · (−g part) + b(d) · (P P part)` for every `d`,
when the photon joins two chains. -/
theorem preIntegrandMCD_eq_mcdPart (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    {hss : List (List (Fin Γ.g.nH))} {vT : Fin Γ.g.nV} (hoc : openChains t = some hss)
    (hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hpc : ∀ hs ∈ hss, photonCount (Γ := Γ) hs < 2) (d : ℂ) :
    preIntegrandMCD t H η d =
      -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i).1 * mcdPart t H η false d +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q
          t.factorTerm.kin.i).2 * mcdPart t H η true d := by
  have hany : (hss.any fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false := by
    rw [List.any_eq_false]
    intro hs h
    simpa using hpc hs h
  unfold preIntegrandMCD mcdPart
  rw [hoc, hv]
  simp only [multiChainAmpD, hany, Bool.false_eq_true, ↓reduceIte]
  exact alg_split' _ _ _ _ _ _ _

/-- **[R.15a.3.E.h2y13am]** Both parts are polynomial in `d` of degree at most `18 ∑ |hs|`, a bound
free of the hard split. -/
theorem polyOnDeg_mcdPart (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    {hss : List (List (Fin Γ.g.nH))} (hoc : openChains t = some hss)
    (hlab : ∀ hs ∈ hss, ∀ (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)),
      (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true) →
      ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
        (gluonTermsD t.factorTerm H η h).map fun x => (h, x)).sections.flatMap
          (mdLine t.factorTerm H η pm hs μT ρ),
        s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
          ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0) (b : Bool) :
    PolyOnDeg (hss.map fun hs => 18 * hs.length).sum {d | d ≠ 4 ∨ H.lsq = 0}
      (mcdPart t H η b) := by
  unfold mcdPart
  rw [hoc]
  rcases (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · exact PolyOnDeg.const 0
  have hE : ∀ pm ρ (σ : Assign Γ),
      ((pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) →
      PolyOnDeg (hss.map fun hs => 18 * hs.length).sum {d | d ≠ 4 ∨ H.lsq = 0} fun d =>
        (hss.map fun hs => chainEntryD (chainMatMD t.factorTerm H η d pm hs
          (fun h => spin4 (Γ.g.field h) (σ h).1) ρ) σ hs).prod := fun pm ρ σ h =>
    PolyOnDeg.list_prod hss (fun hs => 18 * hs.length) fun hs hs' =>
      polyOnDeg_chainEntryD _ H hx η pm hs _ ρ (hlab hs hs' pm _ ρ h) σ
  refine PolyOnDeg.const_mul _ (PolyOnDeg.sum _ fun σ => PolyOnDeg.const_mul _ ?_)
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact PolyOnDeg.sum _ fun ρ => PolyOnDeg.const_mul _ (hE .metric (some ρ) σ (Or.inr ⟨rfl, rfl⟩))
  · exact hE _ _ σ (Or.inl ⟨rfl, rfl⟩)

/-- **[R.15a.3.E.h2y13an] The uniform several-chain `ε`-split:** [R.15a.3.E.h2y13y] with any
`N ≥ 18 ∑ |hs|`, the same for all hard splits and all `η`, and the named coefficients
[R.15a.3.E.h2y13am] `mcdCoeff t N H η`. -/
theorem preIntegrandMCD_eq_split_unif (t : Term Γ) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ)
    {hss : List (List (Fin Γ.g.nH))} {vT : Fin Γ.g.nV} (hoc : openChains t = some hss)
    (hv : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (hpc : ∀ hs ∈ hss, photonCount (Γ := Γ) hs < 2)
    (hlab : ∀ hs ∈ hss, ∀ (pm : PhotonMode) (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)),
      (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true) →
      ∀ s ∈ ((chainGluonReps (Γ := Γ) hs).map fun h =>
        (gluonTermsD t.factorTerm H η h).map fun x => (h, x)).sections.flatMap
          (mdLine t.factorTerm H η pm hs μT ρ),
        s.1 ≠ 0 → ltCount s.2 = 2 → ∃ ℓs : List ℕ, ℓs.Nodup ∧
          ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0)
    {N : ℕ} (hN : (hss.map fun hs => 18 * hs.length).sum ≤ N)
    {ε : ℂ} (hε : ε ≠ 0 ∨ H.lsq = 0) :
    preIntegrandMCD t H η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
        splitCoeff t j ε * mcdCoeff t N H η j := by
  have hd : (4 - 2 * ε) ∈ {d : ℂ | d ≠ 4 ∨ H.lsq = 0} := by
    rcases hε with h | h
    · exact Or.inl fun h' => h (by linear_combination -h' / 2)
    · exact Or.inr h
  have hp := fun b => ((polyOnDeg_mcdPart t H hx η hoc hlab b).mono hN).eq_sum_nodeCoeff
    (fun d hd => Or.inl hd) hd
  rw [preIntegrandMCD_eq_mcdPart t H η hoc hv hpc, hp false, hp true, Finset.sum_product,
    Fintype.sum_bool]
  simp only [splitCoeff, mcdCoeff, ↓reduceIte, Bool.false_eq_true, Finset.mul_sum]
  rw [add_comm]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => by ring)
    (Finset.sum_congr rfl fun k _ => by ring)

/-! ### [R.15a.3.E.h2y13ao] The N1 labellings -/

section Relabel

variable {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.E.h2y13ao]** [R.15a.3.E.h2y13ag] in the uniform form [R.15a.3.E.h2y13an]: the bound
on `N` is read off the chains of `Γ`, for all labellings, hard splits and `η`. -/
theorem preIntegrandMCD_relabel_eq_split_unif (k : Kin nf)
    (R : MomentumRouting (Γ.relabel σV σH)) (H : HardSplit (Γ.relabel σV σH))
    (hx : H.extra = true) (η : ℝ) {vT : Fin Γ.g.nV} {hss : List (List (Fin Γ.g.nH))}
    {g : Fin Γ.g.nH} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (hG : OneGluon Γ g) (ho : openChains (Term.base k R.unrelabel) = some hss)
    (hpc : ∀ hs ∈ hss, photonCount (Γ := Γ) hs < 2) (hC : ∀ hs ∈ hss, ChainOK Γ g hs)
    {N : ℕ} (hN : (hss.map fun hs => 18 * hs.length).sum ≤ N)
    {ε : ℂ} (hε : ε ≠ 0 ∨ H.lsq = 0) :
    preIntegrandMCD (Term.base k R) H η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
        splitCoeff (Term.base k R) j ε * mcdCoeff (Term.base k R) N H η j := by
  obtain ⟨hss₁, h1, hp⟩ := openChains_unrelabel_of_gluonPair (σV := σV) k R ht
    (fun v hv _ => hu v hv _) (fun h h' => (hG.gl _).2 (((hG.gl h).1 h').elim
      (fun e => .inr (by rw [e])) fun e => .inl (by rw [e, Γ.g.pair_invol]))) ho
  refine preIntegrandMCD_eq_split_unif _ H hx η h1 (findTarget_relabel ht)
    (fun hs hh => ?_) (fun hs hh pm μT ρ hρ => ?_) (le_of_eq_of_le ?_ hN) hε
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hh)
    exact (photonCount_unrelabel a).trans_lt (hpc a ha)
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hh)
    exact fun s hs' h0 _ =>
      ((hC a ha).relabel hu).mdLine_paired hG.relabel _ H η pm μT ρ
        (hρ.imp (fun h => h.1) fun h => h.2) s hs' h0
  · refine ((hp.map fun hs => 18 * hs.length).sum_eq).trans ?_
    rw [List.map_map]
    exact congrArg List.sum (List.map_congr_left fun hs _ =>
      congrArg (18 * ·) (List.length_map (as := hs) σH))

end Relabel

section N1

open CtGraphs

variable (f g : Fin nf)

/-- **[R.15a.3.E.h2y13ao] N1 on every labelling of `catEarsVertexLeftFG`, uniform form:**
[R.15a.3.E.h2y13ah] with `N = 108 = 18 · 6` for every labelling, base term, hard split and `η`, and
the coefficients [R.15a.3.E.h2y13am]. -/
theorem n1L_preIntegrandD_relabel_eq_split_unif
    (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH)) (H : HardSplit _)
    (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0 ∨ H.lsq = 0) :
    preIntegrandD (Term.base k R) H η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (108 + 1),
        splitCoeff (Term.base k R) j ε * mcdCoeff (Term.base k R) 108 H η j := by
  obtain ⟨ht, hu, hG⟩ := n1L_facts f g
  refine (preIntegrandD_eq_MCD _ H η _ hk (openChain_relabel_eq_none_of_legs _ ht ?_)).trans
    (preIntegrandMCD_relabel_eq_split_unif k R H hx η ht hu hG
      (n1L_openChains f g k hk _) (fun hs hh => (n1L_chainOK f g hs hh).1)
      (fun hs hh => (n1L_chainOK f g hs hh).2) (by simp) hε)
  simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]

/-- **[R.15a.3.E.h2y13ao] N1 on every labelling of `catEarsVertexRightFG`, uniform form** (as
`n1L_preIntegrandD_relabel_eq_split_unif`). -/
theorem n1R_preIntegrandD_relabel_eq_split_unif
    (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hk : k.pdf = none)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH)) (H : HardSplit _)
    (hx : H.extra = true) (η : ℝ) {ε : ℂ} (hε : ε ≠ 0 ∨ H.lsq = 0) :
    preIntegrandD (Term.base k R) H η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (108 + 1),
        splitCoeff (Term.base k R) j ε * mcdCoeff (Term.base k R) 108 H η j := by
  obtain ⟨ht, hu, hG⟩ := n1R_facts f g
  refine (preIntegrandD_eq_MCD _ H η _ hk (openChain_relabel_eq_none_of_legs _ ht ?_)).trans
    (preIntegrandMCD_relabel_eq_split_unif k R H hx η ht hu hG
      (n1R_openChains f g k hk _) (fun hs hh => (n1R_chainOK f g hs hh).1)
      (fun hs hh => (n1R_chainOK f g hs hh).2) (by simp) hε)
  simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]

end N1

end DISFact.GE
