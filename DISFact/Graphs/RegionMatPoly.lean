import DISFact.Graphs.ChainMatPoly

/-!
# [R.15c.1] helpers: the pre-integrand of a pair-projected term is a finite `ε`-split

Continuation of `Graphs/ChainMatPoly.lean` for the region terms `C_R Γ` (DIS terms with quark pair
projections, pre-integrand [GE.E26c] through [GE.E26b]). In the scheme `r = 2` with no hard
direction and `l_reg² = 0`:

* functions of `d` that are polynomials of degree `≤ N` ([R.15c.1.h117]) are closed under sums,
  products and `d`-independent branches; their coefficients are fixed linear combinations of the
  values at `d = 0, 1, …, N` (Lagrange interpolation, [R.15c.1.h118]), so they inherit
  measurability and bounds from finitely many fixed-`d` values;
* a pre-integrand of the form `−a(d) F_g(d) + b(d) F_PP(d)` ([GE.E23b]) with `F_g`, `F_PP`
  polynomial of degree `≤ N` is a finite `ε`-split with the coefficients [R.15c.1.h109]
  ([R.15c.1.h119]);
* the pair-projected pre-integrand has this form, with `F_pm` the photon-mode parts
  [R.15c.1.h120] of [GE.E26d] / [GE.E26e], polynomial of a degree [R.15c.1.h121] that depends only
  on the term (products of chain matrices, degrees add; [R.15c.1.h122]–h126).
-/

namespace DISFact

namespace GE

open Polynomial Chain

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Polynomials of bounded degree in `d` -/

/-- **[R.15c.1.h117] Polynomial of degree `≤ N` in `d`:** `f d = p(d)` for one polynomial `p`
with `deg p ≤ N`. -/
def PolyLE (N : ℕ) (f : ℂ → ℂ) : Prop :=
  ∃ p : ℂ[X], p.natDegree ≤ N ∧ ∀ d, f d = p.eval d

namespace PolyLE

/-- **[R.15c.1.h117]** Raising the degree bound. -/
theorem mono {N M : ℕ} {f : ℂ → ℂ} (h : PolyLE N f) (hNM : N ≤ M) : PolyLE M f := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨p, hp.trans hNM, hf⟩

/-- **[R.15c.1.h117]** Pointwise equal functions. -/
theorem congr {N : ℕ} {f g : ℂ → ℂ} (h : PolyLE N f) (hfg : ∀ d, f d = g d) : PolyLE N g := by
  obtain ⟨p, hp, hf⟩ := h
  exact ⟨p, hp, fun d => (hfg d).symm.trans (hf d)⟩

/-- **[R.15c.1.h117]** Constants. -/
theorem const (N : ℕ) (c : ℂ) : PolyLE N fun _ => c :=
  ⟨C c, by simp, fun _ => by simp⟩

/-- **[R.15c.1.h117]** Sums. -/
theorem add {N : ℕ} {f g : ℂ → ℂ} (hf : PolyLE N f) (hg : PolyLE N g) :
    PolyLE N fun d => f d + g d := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun d => by simp [hpf, hqg]⟩

/-- **[R.15c.1.h117]** Products: degrees add. -/
theorem mul {N M : ℕ} {f g : ℂ → ℂ} (hf : PolyLE N f) (hg : PolyLE M g) :
    PolyLE (N + M) fun d => f d * g d := by
  obtain ⟨p, hp, hpf⟩ := hf
  obtain ⟨q, hq, hqg⟩ := hg
  exact ⟨p * q, natDegree_mul_le.trans (add_le_add hp hq), fun d => by simp [hpf, hqg]⟩

/-- **[R.15c.1.h117]** Constant multiples. -/
theorem const_mul {N : ℕ} {f : ℂ → ℂ} (c : ℂ) (hf : PolyLE N f) : PolyLE N fun d => c * f d :=
  ((const 0 c).mul hf).mono (by omega)

/-- **[R.15c.1.h117]** Multiplication by a constant on the right. -/
theorem mul_const {N : ℕ} {f : ℂ → ℂ} (c : ℂ) (hf : PolyLE N f) : PolyLE N fun d => f d * c :=
  (hf.mul (const 0 c)).mono (by omega)

/-- **[R.15c.1.h117]** Finite sums. -/
theorem finset_sum {ι : Type*} (s : Finset ι) {N : ℕ} {f : ι → ℂ → ℂ}
    (h : ∀ i ∈ s, PolyLE N (f i)) : PolyLE N fun d => ∑ i ∈ s, f i d := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const N 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- **[R.15c.1.h117]** Sums over a list. -/
theorem list_sum {α : Type*} {N : ℕ} (f : α → ℂ → ℂ) :
    ∀ l : List α, (∀ a ∈ l, PolyLE N (f a)) → PolyLE N fun d => (l.map fun a => f a d).sum
  | [], _ => by simpa using const N 0
  | a :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact (h a (by simp)).add (list_sum f l fun b hb => h b (by simp [hb]))

/-- **[R.15c.1.h117]** Products over a list: degrees add. -/
theorem list_prod {α : Type*} {K : ℕ} (f : α → ℂ → ℂ) :
    ∀ l : List α, (∀ a ∈ l, PolyLE K (f a)) →
      PolyLE (K * l.length) fun d => (l.map fun a => f a d).prod
  | [], _ => by simpa using const 0 1
  | a :: l, h => by
    simp only [List.map_cons, List.prod_cons]
    exact ((h a (by simp)).mul (list_prod f l fun b hb => h b (by simp [hb]))).mono
      (le_of_eq (by rw [List.length_cons, Nat.mul_succ, Nat.add_comm]))

/-- **[R.15c.1.h117]** A `d`-independent branch. -/
theorem ite {N : ℕ} (p : Prop) [Decidable p] {f g : ℂ → ℂ} (hf : PolyLE N f) (hg : PolyLE N g) :
    PolyLE N fun d => if p then f d else g d := by
  by_cases hp : p
  · simpa [hp] using hf
  · simpa [hp] using hg

end PolyLE

/-- **[R.15c.1.h118] Interpolation coefficients:** the `k`-th coefficient of the Lagrange
interpolation polynomial of `f` at the nodes `d = 0, 1, …, N`, a fixed linear combination
`∑ᵢ f(i) wₖᵢ` of the values of `f` at these nodes (inverse Vandermonde). -/
noncomputable def interpCoeff (N : ℕ) (f : ℂ → ℂ) (k : ℕ) : ℂ :=
  ∑ i ∈ Finset.range (N + 1),
    f i * (Lagrange.basis (Finset.range (N + 1)) (fun i : ℕ => (i : ℂ)) i).coeff k

/-- **[R.15c.1.h118] A polynomial of degree `≤ N` is the sum of its interpolation
coefficients:** `f d = ∑_{k ≤ N} interpCoeff N f k · d^k`. -/
theorem PolyLE.eq_sum_interpCoeff {N : ℕ} {f : ℂ → ℂ} (h : PolyLE N f) (d : ℂ) :
    f d = ∑ k ∈ Finset.range (N + 1), interpCoeff N f k * d ^ k := by
  obtain ⟨p, hp, hf⟩ := h
  have hinj : Set.InjOn (fun i : ℕ => (i : ℂ)) (Finset.range (N + 1) : Set ℕ) :=
    fun a _ b _ hab => by simpa using hab
  have hdeg : p.degree < (Finset.range (N + 1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast Nat.lt_succ_self N)
  have hp' := Lagrange.eq_interpolate hinj hdeg
  have hcoeff : ∀ k, p.coeff k = interpCoeff N f k := by
    intro k
    conv_lhs => rw [hp']
    simp only [Lagrange.interpolate_apply, finsetSum_coeff, coeff_C_mul, interpCoeff, ← hf]
  rw [hf d, eval_eq_sum_range' (Nat.lt_succ_of_le hp) d]
  simp only [hcoeff]

/-! ### The `ε`-split from a photon-mode decomposition -/

/-- **[R.15c.1.h119] Pieces of the `ε`-split from photon-mode parts:** for functions
`F pm L η d` (polynomial in `d`), the `d^k` interpolation coefficient [R.15c.1.h118] of the part
of photon mode `−g` (`b = false`) or `P P` (`b = true`), for `j = (b, k)`. -/
noncomputable def modePiece (F : PhotonMode → FullLoop Γ → ℝ → ℂ → ℂ) (N : ℕ) (j : Bool × ℕ)
    (L : FullLoop Γ) (η : ℝ) : ℂ :=
  interpCoeff N (F (if j.1 then .momenta else .metric) L η) j.2

/-- **[R.15c.1.h119] A pre-integrand `−a(d) F_g(d) + b(d) F_PP(d)` is a finite `ε`-split:** if
at `dir = 0`, `l_reg² = 0` the pre-integrand [GE.E26] of `t` is `−a F_g + b F_PP` with the
projector split [GE.E23b] and photon-mode parts polynomial in `d` of degree `≤ N`, then at
`d = 4 − 2ε` it is `∑ⱼ cⱼ(ε) pⱼ(L, η)` with the coefficients [R.15c.1.h109] and the pieces
[R.15c.1.h119]. -/
theorem preIntegrandD_eq_split_of_modes (t : Term Γ) (F : PhotonMode → FullLoop Γ → ℝ → ℂ → ℂ)
    (N : ℕ) (hF : ∀ L η d, preIntegrandD t ⟨0, L, 0, true⟩ η d =
      -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i).1 * F .metric L η d +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i).2 * F .momenta L η d)
    (hpoly : ∀ pm L η, PolyLE N (F pm L η)) (ε : ℂ) (L : FullLoop Γ) (η : ℝ) :
    preIntegrandD t ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (N + 1),
        splitCoeff t j ε * modePiece F N j L η := by
  rw [hF, (hpoly .metric L η).eq_sum_interpCoeff, (hpoly .momenta L η).eq_sum_interpCoeff]
  simp only [Finset.sum_product, Fintype.sum_bool, splitCoeff, Term.factorTerm, modePiece, ↓reduceIte,
    Bool.false_eq_true, Finset.mul_sum]
  rw [add_comm]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring

/-! ### Photon-mode parts of the pair-projected pre-integrand -/

/-- **[R.15c.1.h120] Photon-mode part of [GE.E26d]:** [GE.E26d] with the hard matrix
`−a M^{g} + b M^{PP}` [GE.E24x] replaced by the matrix of photon mode `pm`. -/
noncomputable def ppTModeD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs : List (Fin Γ.g.nH))
    (vT : Fin Γ.g.nV) (pm : PhotonMode) (d : ℂ) : ℂ :=
  match t.pairProj, hs.head?, hs.getLast? with
  | [p], some h0, some hk =>
    let tE := t
    let t := t.factorTerm
    1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor tE σ H.loops vT *
          ∑ u : Fin 4, ∑ v : Fin 4,
            pairHardMatD t H η d pm hs (fun h => spin4 (Γ.g.field h) (σ h).1) u v *
              pairSpinFactor tE H.loops η (Function.update (Function.update
                (fun h => spin4 (Γ.g.field h) (σ h).1) hk u) (Γ.g.pair h0) v) (pairFlow p)
  | _, _, _ => 0

/-- **[R.15c.1.h120] Photon-mode amplitude of [GE.E26e]:** the amplitude `amp pm` of [GE.E26e]
at the assignment `σ`. -/
noncomputable def ppNestAmpD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs : List (Fin Γ.g.nH))
    (cs : List (ℕ × ℕ)) (σ : Assign Γ) (h0 hk : Fin Γ.g.nH) (pm : PhotonMode) (d : ℂ) : ℂ :=
  let μT : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1
  let chs := (((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections).map fun ch =>
        ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)
  let a₀ := spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1
  let b₀ := spin4 (Γ.g.field h0) (σ h0).1
  if chs.all (fun ch => (pairPieceLines t H η pm hs cs ch).all labelsPaired) then
    (chs.map fun ch => (ch.map fun e => e.2.1).prod *
      pairNestAmpD H d (pairPieceLines t H η pm hs cs ch) a₀ b₀).sum
  else 0

/-- **[R.15c.1.h120] Photon-mode part of [GE.E26e]:** [GE.E26e] with `−a amp_g + b amp_PP`
replaced by the amplitude [R.15c.1.h120] `ppNestAmpD` of photon mode `pm`. -/
noncomputable def ppNModeD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs : List (Fin Γ.g.nH))
    (vT : Fin Γ.g.nV) (pm : PhotonMode) (d : ℂ) : ℂ :=
  match pairCuts hs t.pairProj, hs.head?, hs.getLast? with
  | some cs, some h0, some hk =>
    let tE := t
    let t := t.factorTerm
    1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t σ * targetFactor tE σ H.loops vT * ppNestAmpD t H η hs cs σ h0 hk pm d
  | _, _, _ => 0

/-- **[R.15c.1.h120] Photon-mode part of [GE.E26c]**: [R.15c.1.h120] `ppTModeD` or `ppNModeD` as
in [GE.E26c]. -/
noncomputable def ppModeD (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) (d : ℂ) : ℂ :=
  match pairChain t, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
  | some hs, some vT =>
    if pairOnTargets hs t.pairProj then ppTModeD t H η hs vT pm d
    else ppNModeD t H η hs vT pm d
  | _, _ => 0

/-- **[R.15c.1.h120]** [GE.E26d] is `−a` times its `−g` part plus `b` times its `P P` part. -/
theorem preIntegrandPPT_eq_modes (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) :
    preIntegrandPPT t H η d hs vT =
      -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1 * ppTModeD t H η hs vT .metric d +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 * ppTModeD t H η hs vT .momenta d := by
  unfold preIntegrandPPT ppTModeD
  rcases t.pairProj with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rcases hs.head? with _ | h0 <;>
    rcases hs.getLast? with _ | hk <;> try (simp; done)
  dsimp only
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => by ring

/-- **[R.15c.1.h120]** [GE.E26e] is `−a` times its `−g` part plus `b` times its `P P` part. -/
theorem preIntegrandPPN_eq_modes (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) :
    preIntegrandPPN t H η d hs vT =
      -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1 * ppNModeD t H η hs vT .metric d +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 * ppNModeD t H η hs vT .momenta d := by
  unfold preIntegrandPPN ppNModeD
  rcases pairCuts hs t.pairProj with _ | cs <;> rcases hs.head? with _ | h0 <;>
    rcases hs.getLast? with _ | hk <;> try (simp; done)
  dsimp only
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold ppNestAmpD
  dsimp only
  ring

/-- **[R.15c.1.h120]** [GE.E26c] is `−a` times its `−g` part plus `b` times its `P P` part. -/
theorem preIntegrandPPD_eq_modes (t : Term Γ) (hpp : t.pairProj ≠ []) (H : HardSplit Γ) (η : ℝ)
    (d : ℂ) :
    preIntegrandPPD t H η d =
      -(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i).1 * ppModeD t H η .metric d +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.kin.Q t.kin.i).2 * ppModeD t H η .momenta d := by
  have hg : openChainG t = none := by
    have he : t.pairProj.isEmpty = false := List.isEmpty_eq_false_iff.mpr hpp
    unfold openChainG
    split
    · rfl
    · split
      · rfl
      · simp [he]
  unfold preIntegrandPPD ppModeD
  rcases pairChain t with _ | hs <;>
    rcases (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT <;>
    try (simp [preIntegrandGD, hg]; done)
  dsimp only
  split_ifs
  · exact preIntegrandPPT_eq_modes t H η d hs vT
  · exact preIntegrandPPN_eq_modes t H η d hs vT

/-- **[R.15c.1.h120]** A term with a pair projection has no open chain [GE.E24]. -/
theorem openChain_eq_none_of_pairProj (t : Term Γ) (hpp : t.pairProj ≠ []) :
    openChain t = none := by
  have h' : t.pairProj.isEmpty = false := by simpa using hpp
  unfold openChain
  split
  · rfl
  split
  · rfl
  simp [h']

/-- **[R.15c.1.h120]** A term with a pair projection has no open chains [GE.E24n]. -/
theorem openChains_eq_none_of_pairProj (t : Term Γ) (hpp : t.pairProj ≠ []) :
    openChains t = none := by
  have h' : t.pairProj.isEmpty = false := by simpa using hpp
  unfold openChains
  split
  · rfl
  simp [h']

/-- **[R.15c.1.h120]** The pre-integrand [GE.E26] of a DIS term with a pair projection is
[GE.E26c]. -/
theorem preIntegrandD_eq_PPD (t : Term Γ) (hpdf : t.kin.pdf = none) (hpp : t.pairProj ≠ [])
    (H : HardSplit Γ) (η : ℝ) (d : ℂ) : preIntegrandD t H η d = preIntegrandPPD t H η d := by
  simp [preIntegrandD, preIntegrandMCD, hpdf, openChain_eq_none_of_pairProj t hpp,
    openChains_eq_none_of_pairProj t hpp]

/-! ### Degree bounds of the photon-mode parts -/

/-- **[R.15c.1.h121] Degree bound of a pair-projected term:** `(36 |hs| + 2)(|cs| + 2)` for the
chain `hs` [GE.E24u] and the nested cut positions `cs` [GE.E24y3] (`cs = []` for a projection on
the target lines); `0` without a chain. Depends only on the term. -/
def ppDeg (t : Term Γ) : ℕ :=
  match pairChain t with
  | some hs => (36 * hs.length + 2) * (((pairCuts hs t.pairProj).getD []).length + 2)
  | none => 0

/-- **[R.15c.1.h122]** The gluon choices of [GE.E24l] (inner gluon terms [GE.E23a], target gluons
[GE.E24m]) have short ends [R.15c.1.h102]. -/
theorem chs_short (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (μT : Fin Γ.g.nH → Fin 4)
    {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    (hch : ch ∈ ((innerGluonReps (Γ := Γ)).map fun h =>
      (gluonTermsD t H η h).map fun x => (h, x)).sections) :
    ∀ e ∈ ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT), e.2.2.1.short ∧ e.2.2.2.short := by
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

/-- **[R.15c.1.h123]** The product of a sublist of the chain factors [GE.E24f] has words of
length `≤ 18 |hs|`. -/
theorem len_foldr_sublist (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, e.2.2.1.short ∧ e.2.2.2.short) {Ls : List (List (FTerm (Fin 4 → ℂ)))}
    (hL : Ls.Sublist (chainElemsD t H η pm hs ch)) :
    ∀ s ∈ Ls.foldr fmul fone, s.2.length ≤ 18 * hs.length := by
  obtain ⟨hlen, hel⟩ := chainElemsD_bound t H η pm hs ch hch
  intro s hs'
  have h1 := len_foldr_fmul 9 Ls (fun l hl => hel l (hL.subset hl)) s hs'
  have h2 := hL.length_le
  omega

/-- **[R.15c.1.h124]** Matrix entries of a list sum of scalar multiples. -/
theorem list_sum_smul_apply {α : Type*} (c : α → ℂ) (M : α → Matrix (Fin 4) (Fin 4) ℂ)
    (a b : Fin 4) : ∀ W : List α,
      (W.map fun s => c s • M s).sum a b = (W.map fun s => c s * M s a b).sum
  | [] => by simp
  | s :: W => by simp [list_sum_smul_apply c M a b W]

/-- **[R.15c.1.h124] Entries of a flat-line reduction are polynomial in `d`** at `dir = 0`,
`l_reg² = 0`, scheme `r = 2`, of degree at most the word lengths ([R.15c.1.h98]). -/
theorem polyLE_flatMatD (L : FullLoop Γ) (K : ℕ) (ts : List (FTerm (Fin 4 → ℂ)))
    (hts : ∀ s ∈ ts, s.2.length ≤ K) (a b : Fin 4) :
    PolyLE K fun d => flatMatD (⟨0, L, 0, true⟩ : HardSplit Γ) d ts a b := by
  obtain ⟨W, hW, hd⟩ := flatMatD_eq_poly (Γ := Γ) (⟨0, L, 0, true⟩ : HardSplit Γ) rfl rfl ts
  refine (PolyLE.list_sum (fun s d => s.1.eval d *
      (s.2.map fun a => DiracModel4.γ (a.vecOf (fun _ => 0) 0)).prod a b) W
      fun s hs => ?_).congr fun d => ?_
  · obtain ⟨u, hu, hdeg⟩ := hW s hs
    exact PolyLE.mul_const _ ⟨s.1, hdeg.trans (hts u hu), fun _ => rfl⟩
  · rw [hd d, list_sum_smul_apply]

/-- **[R.15c.1.h124]** Entries of the hard matrix [GE.E24x] are polynomial in `d` of degree
`≤ 18 |hs|`. -/
theorem polyLE_pairHardMatD (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4) (a b : Fin 4) :
    PolyLE (18 * hs.length) fun d => pairHardMatD t ⟨0, L, 0, true⟩ η d pm hs μT a b := by
  unfold pairHardMatD
  refine polyLE_flatMatD L _ _ ?_ a b
  intro s hs'
  rw [List.mem_flatMap] at hs'
  obtain ⟨ch, hch, hs'⟩ := hs'
  have hshort : ∀ e ∈ ch ++ tgtGluonReps.map (tgtGluonKEntry t ⟨0, L, 0, true⟩ μT),
      e.2.2.1.short ∧ e.2.2.2.short := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact chs_short t _ η μT hch e (List.mem_append_left _ he)
    · obtain ⟨h, -, rfl⟩ := List.mem_map.mp he
      dsimp only [tgtGluonKEntry]
      split
      · split <;> simp [GEnd.short]
      · simp [tgtGluonEntry, GEnd.short]
  exact len_fsmul (len_foldr_sublist t _ η pm hs _ hshort
    ((List.dropLast_sublist _).trans (List.drop_sublist _ _))) s hs'

/-- **[R.15c.1.h125]** The pieces [GE.E24z2] have words of length `≤ 36 |hs| + 2`. -/
theorem len_pairPieceLines (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (cs : List (ℕ × ℕ)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, e.2.2.1.short ∧ e.2.2.2.short) :
    ∀ l ∈ pairPieceLines t H η pm hs cs ch, ∀ s ∈ l, s.2.length ≤ 36 * hs.length + 2 := by
  have hline : ∀ a e, ∀ s ∈ (elemSlice (chainElemsD t H η pm hs ch) a e).foldr fmul fone,
      s.2.length ≤ 18 * hs.length := fun a e =>
    len_foldr_sublist t H η pm hs ch hch ((List.take_sublist _ _).trans (List.drop_sublist _ _))
  have hp : ∀ s ∈ gPlusLine, s.2.length ≤ 1 := by simp [gPlusLine]
  have hm : ∀ s ∈ gMinusLine, s.2.length ≤ 1 := by simp [gMinusLine]
  intro l hl s hs'
  unfold pairPieceLines at hl
  dsimp only at hl
  split at hl
  · simp only [List.mem_cons, List.mem_append, List.mem_map, List.not_mem_nil, or_false] at hl
    rcases hl with (rfl | ⟨x, -, rfl⟩) | rfl
    · exact (hline _ _ s hs').trans (by omega)
    · exact (len_fmul (hline _ _) (len_fmul hp (len_fmul (hline _ _) hm)) s hs').trans (by omega)
    · exact (len_fmul (hline _ _) (len_fmul hp (hline _ _)) s hs').trans (by omega)
  · simp at hl

/-- **[R.15c.1.h125]** There are at most `|cs| + 2` pieces [GE.E24z2]. -/
theorem length_pairPieceLines_le (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    (hs : List (Fin Γ.g.nH)) (cs : List (ℕ × ℕ)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    (pairPieceLines t H η pm hs cs ch).length ≤ cs.length + 2 := by
  unfold pairPieceLines
  dsimp only
  split
  · simp only [List.length_cons, List.length_append, List.length_map, List.length_zip,
      List.length_tail, List.length_nil]
    omega
  · simp

/-- **[R.15c.1.h125] The amplitude [GE.E24z4] is polynomial in `d`:** degree `≤ K · |ls|` when
every piece has words of length `≤ K` (degrees add over the pieces). -/
theorem polyLE_pairNestAmpD (L : FullLoop Γ) (K : ℕ) (ls : List (List (FTerm (Fin 4 → ℂ))))
    (hls : ∀ l ∈ ls, ∀ s ∈ l, s.2.length ≤ K) (a b : Fin 4) :
    PolyLE (K * ls.length) fun d => pairNestAmpD (⟨0, L, 0, true⟩ : HardSplit Γ) d ls a b := by
  unfold pairNestAmpD
  rcases ls with _ | ⟨hard, rest⟩
  · exact PolyLE.const _ 0
  dsimp only
  rcases hr : rest.reverse with _ | ⟨outer, midsRev⟩
  · exact PolyLE.const _ 0
  dsimp only
  have hlen : rest.length = midsRev.length + 1 := by
    rw [← List.length_reverse, hr, List.length_cons]
  have hmem : ∀ l ∈ midsRev, l ∈ rest := fun l hl => by
    rw [← List.mem_reverse, hr]
    exact List.mem_cons_of_mem _ hl
  have hout : outer ∈ rest := by
    rw [← List.mem_reverse, hr]
    exact List.mem_cons_self ..
  have h1 : PolyLE K fun d => ∑ u : Fin 4, ∑ v : Fin 4,
      flatMatD (⟨0, L, 0, true⟩ : HardSplit Γ) d hard u v *
        ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)) v u :=
    PolyLE.finset_sum _ fun u _ => PolyLE.finset_sum _ fun v _ =>
      PolyLE.mul_const _ (polyLE_flatMatD L K hard (hls hard (by simp)) u v)
  have h2 : PolyLE (K * midsRev.length) fun d =>
      (midsRev.map fun m => Matrix.trace (flatMatD (⟨0, L, 0, true⟩ : HardSplit Γ) d m)).prod :=
    PolyLE.list_prod (fun m d => Matrix.trace (flatMatD (⟨0, L, 0, true⟩ : HardSplit Γ) d m))
      midsRev fun m hm => PolyLE.finset_sum _ fun i _ =>
        polyLE_flatMatD L K m (hls m (List.mem_cons_of_mem _ (hmem m hm))) i i
  have h3 := polyLE_flatMatD L K outer (hls outer (List.mem_cons_of_mem _ hout)) a b
  refine ((h1.mul h2).mul h3).mono (le_of_eq ?_)
  rw [List.length_cons, hlen]
  ring

/-- **[R.15c.1.h125]** The photon-mode amplitude [R.15c.1.h120] of [GE.E26e] is polynomial in `d`
of degree `≤ (36 |hs| + 2)(|cs| + 2)`. -/
theorem polyLE_ppNestAmpD (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (hs : List (Fin Γ.g.nH))
    (cs : List (ℕ × ℕ)) (σ : Assign Γ) (h0 hk : Fin Γ.g.nH) (pm : PhotonMode) :
    PolyLE ((36 * hs.length + 2) * (cs.length + 2))
      (ppNestAmpD t ⟨0, L, 0, true⟩ η hs cs σ h0 hk pm) := by
  unfold ppNestAmpD
  dsimp only
  refine PolyLE.ite _ (PolyLE.list_sum _ _ fun ch hch => PolyLE.const_mul _ ?_) (PolyLE.const _ 0)
  rw [List.mem_map] at hch
  obtain ⟨c, hc, rfl⟩ := hch
  exact (polyLE_pairNestAmpD L _ _ (len_pairPieceLines t _ η pm hs cs _
    (chs_short t _ η _ hc)) _ _).mono
    (Nat.mul_le_mul_left _ (length_pairPieceLines_le t _ η pm hs cs _))

/-- **[R.15c.1.h125] The photon-mode parts [R.15c.1.h120] of [GE.E26c] are polynomial in `d`** at
`dir = 0`, `l_reg² = 0`, scheme `r = 2`, of degree `≤ ppDeg t` [R.15c.1.h121], for every loop
momentum and `η`. -/
theorem polyLE_ppModeD (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode) :
    PolyLE (ppDeg t) (ppModeD t ⟨0, L, 0, true⟩ η pm) := by
  unfold ppModeD ppDeg
  rcases pairChain t with _ | hs
  · exact PolyLE.const _ 0
  rcases (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with _ | vT
  · exact PolyLE.const _ 0
  dsimp only
  refine PolyLE.ite _ ?_ ?_
  · unfold ppTModeD
    simp only [show t.factorTerm.pairProj = t.pairProj from rfl]
    rcases t.pairProj with _ | ⟨p, _ | ⟨p', ps⟩⟩ <;> rcases hs.head? with _ | h0 <;>
      rcases hs.getLast? with _ | hk <;> try exact PolyLE.const _ 0
    dsimp only
    refine (PolyLE.const_mul _ (PolyLE.finset_sum _ fun σ _ => PolyLE.const_mul _
      (PolyLE.finset_sum _ fun u _ => PolyLE.finset_sum _ fun v _ =>
        PolyLE.mul_const _ (polyLE_pairHardMatD t.factorTerm L η pm hs _ u v)))).mono ?_
    nlinarith
  · unfold ppNModeD
    simp only [show t.factorTerm.pairProj = t.pairProj from rfl]
    rcases hc : pairCuts hs t.pairProj with _ | cs <;> rcases hs.head? with _ | h0 <;>
      rcases hs.getLast? with _ | hk <;> try exact PolyLE.const _ 0
    dsimp only
    exact PolyLE.const_mul _ (PolyLE.finset_sum _ fun σ _ => PolyLE.const_mul _
      (by simpa using polyLE_ppNestAmpD t.factorTerm L η hs cs σ h0 hk pm))

/-! ### The `ε`-split of a pair-projected term -/

/-- **[R.15c.1.h126] Pieces of the `ε`-split of a pair-projected term:** [R.15c.1.h119] for the
photon-mode parts [R.15c.1.h120] of [GE.E26c] at `dir = 0`, `l_reg² = 0`, degree
[R.15c.1.h121]. -/
noncomputable def regionPiece (t : Term Γ) (j : Bool × ℕ) (L : FullLoop Γ) (η : ℝ) : ℂ :=
  modePiece (fun pm L η d => ppModeD t ⟨0, L, 0, true⟩ η pm d) (ppDeg t) j L η

/-- **[R.15c.1.h126] The pre-integrand of a pair-projected term is a finite `ε`-split:** for a
DIS term (no PDF operator) with a pair projection, the pre-integrand [GE.E26] at `dir = 0`,
`l_reg² = 0`, scheme `r = 2`, `d = 4 − 2ε` is `∑ⱼ cⱼ(ε) pⱼ(L, η)` over
`j ∈ Bool × {0, …, ppDeg t}`, with the coefficients [R.15c.1.h109] and the pieces
[R.15c.1.h126], which do not depend on `ε`. -/
theorem preIntegrandD_eq_split_region (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hpp : t.pairProj ≠ []) (ε : ℂ) (L : FullLoop Γ) (η : ℝ) :
    preIntegrandD t ⟨0, L, 0, true⟩ η (4 - 2 * ε) =
      ∑ j ∈ (Finset.univ : Finset Bool) ×ˢ Finset.range (ppDeg t + 1),
        splitCoeff t j ε * regionPiece t j L η :=
  preIntegrandD_eq_split_of_modes t _ _
    (fun _ η d => (preIntegrandD_eq_PPD t hpdf hpp _ η d).trans (preIntegrandPPD_eq_modes t hpp _ η d))
    (fun pm L η => polyLE_ppModeD t L η pm) ε L η

/-- **[R.15c.1.h132] Interpolation form of the pieces:** each piece [R.15c.1.h126] is a fixed
linear combination of the photon-mode parts [R.15c.1.h120] at `d = 0, 1, …, ppDeg t`, so
measurability, bounds and `η`-limits of the pieces follow from those of the photon-mode parts at
these finitely many fixed dimensions. -/
theorem regionPiece_eq_sum (t : Term Γ) (j : Bool × ℕ) (L : FullLoop Γ) (η : ℝ) :
    regionPiece t j L η = ∑ i ∈ Finset.range (ppDeg t + 1),
      ppModeD t ⟨0, L, 0, true⟩ η (if j.1 then .momenta else .metric) i *
        (Lagrange.basis (Finset.range (ppDeg t + 1)) (fun i : ℕ => (i : ℂ)) i).coeff j.2 :=
  rfl

/-! ### Toward the `d = 4` bridge: the photon layer -/

/-- **[R.15c.1.h130] The photon weight [GE.E7] is the projector split [GE.E23b]:**
`w_i(ρ, ρ') = a_i (−g_{ρρ'}) + b_i P_ρ P_{ρ'}` in every dimension `d`. -/
theorem photonWeight_eq_split (d : ℂ) (P q : LC) (Q : ℝ) (i : StructFn) (ρ ρ' : Fin 4) :
    photonWeight d P q Q i ρ ρ' =
      (photonSplit d P q Q i).1 * (if ρ = ρ' then -DiracModel4.η ρ else 0) +
        (photonSplit d P q Q i).2 * (cvec P ρ * cvec P ρ') := by
  cases i <;> simp only [photonWeight, photonSplit, div_eq_mul_inv, mul_inv, ← inv_pow] <;> ring

/-- **[R.15c.1.h131] Photon layer of [GE.E13]:** the contraction of the photon weight [GE.E7]
with the hadronic tensor `X` of a DIS term is `a · (−g)·X + b · P P·X`, the form of [GE.E26]
(`d = 4` in [GE.E13]). -/
theorem sum_photonWeight_mul (d : ℂ) (P q : LC) (Q : ℝ) (i : StructFn) (X : Fin 4 → Fin 4 → ℂ) :
    ∑ ρL : Fin 4, ∑ ρR : Fin 4, photonWeight d P q Q i ρL ρR * X ρL ρR =
      (photonSplit d P q Q i).1 * ∑ ρ : Fin 4, -DiracModel4.η ρ * X ρ ρ +
        (photonSplit d P q Q i).2 *
          ∑ ρL : Fin 4, ∑ ρR : Fin 4, cvec P ρL * cvec P ρR * X ρL ρR := by
  have h : ∀ ρL ρR, photonWeight d P q Q i ρL ρR * X ρL ρR =
      (photonSplit d P q Q i).1 * (if ρL = ρR then -DiracModel4.η ρL * X ρL ρR else 0) +
        (photonSplit d P q Q i).2 * (cvec P ρL * cvec P ρR * X ρL ρR) := fun ρL ρR => by
    rw [photonWeight_eq_split]
    split_ifs <;> ring
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

end GE

end DISFact
