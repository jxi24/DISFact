import DISFact.Assembly.UVCatEarsCtFGHint
import DISFact.Assembly.UVCatEarsCtFGScale

/-!
# [R.15a.3.E.h2w54]–[R.15a.3.E.h2w62] Chain matrices of gluon-free terms as products of naive values

Step (i') of the `hint` plan (B67, "E.h2 hex0 (ctQuark FG) `hint`"). For a gluon-free term at
`dir = 0` the chain matrices used by the several-chain amplitude are the products of the naive
values `fval` of the (photon-substituted) chain factors (used for the `ctCurrent` skeletons by
[R.15a.3.E.h2x8], [R.15a.3.E.h2x9]). The `ctQuark` FG instances [R.15a.3.E.h2w63]–[R.15a.3.E.h2w65] are in
`Archive/UVCatEarsCtFGHintChainQTLEG.lean` (Q-TLEG).
-/

namespace DISFact.CtGraphs

open DISFact.GE DISFact.Chain

variable {nf : ℕ}

/-- **[R.15a.3.E.h2w54] Optional photon substitution:** the identity for `none`, [GE.E24p]'s
`photonSubst n r` for `some r`. -/
noncomputable def optSubst (n : ℕ) (ρ : Option (Fin 4)) (ts : List (FTerm (Fin 4 → ℂ))) :
    List (FTerm (Fin 4 → ℂ)) :=
  match ρ with
  | none => ts
  | some r => photonSubst n r ts

/-- **[R.15a.3.E.h2w54]** The photon substitution is multiplicative. -/
theorem photonSubst_fmul (n : ℕ) (r : Fin 4) (ts us : List (FTerm (Fin 4 → ℂ))) :
    photonSubst n r (fmul ts us) = fmul (photonSubst n r ts) (photonSubst n r us) := by
  simp [photonSubst, fmul, List.map_flatMap, List.flatMap_map, Function.comp_def]

/-- **[R.15a.3.E.h2w54]** The optional photon substitution through a product of flat lines. -/
theorem optSubst_foldr (n : ℕ) (ρ : Option (Fin 4)) (l : List (List (FTerm (Fin 4 → ℂ)))) :
    optSubst n ρ (l.foldr fmul fone) = (l.map (optSubst n ρ)).foldr fmul fone := by
  cases ρ with
  | none => rw [show optSubst n none = id from rfl, List.map_id]; rfl
  | some r =>
    induction l with
    | nil => simp [optSubst, fone, photonSubst]
    | cons a l ih =>
      simp only [optSubst, List.foldr_cons, List.map_cons] at ih ⊢
      rw [photonSubst_fmul, ih]

/-- **[R.15a.3.E.h2w55]** `fval` of a product of flat lines. -/
theorem fval_foldr_fmul (l : List (List (FTerm (Fin 4 → ℂ)))) :
    fval (l.foldr fmul fone) = (l.map fval).prod := by
  induction l with
  | nil => exact fval_fone
  | cons a l ih => rw [List.foldr_cons, fval_fmul, ih, List.map_cons, List.prod_cons]

/-- **[R.15a.3.E.h2w56]** The photon substitution fixes a label-free term. -/
theorem photonSubst_single_of_labelFree (n : ℕ) (r : Fin 4) (s : FTerm (Fin 4 → ℂ))
    (h : labelFree s.2 = true) : photonSubst n r [s] = [s] := by
  obtain ⟨c, w⟩ := s
  simp only [photonSubst, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, true_and,
    and_true]
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [labelFree, List.all_cons, Bool.and_eq_true] at h ih
    cases a with
    | vec v => simp only [List.map_cons, ih h.2]
    | idx k => simp at h
    | lT => simp at h

/-- **[R.15a.3.E.h2w56]** The optional photon substitution does not change `fval` of a flat line
whose nonzero terms are label-free. -/
theorem fval_optSubst_of_labelFree (n : ℕ) (ρ : Option (Fin 4)) (xs : List (FTerm (Fin 4 → ℂ)))
    (h : ∀ s ∈ xs, s.1 ≠ 0 → labelFree s.2 = true) : fval (optSubst n ρ xs) = fval xs := by
  cases ρ with
  | none => rfl
  | some r =>
    simp only [optSubst]
    induction xs with
    | nil => simp [photonSubst, fval]
    | cons s xs ih =>
      have ih' := ih fun s' hs' => h s' (List.mem_cons_of_mem _ hs')
      have hsplit : ∀ ys : List (FTerm (Fin 4 → ℂ)), photonSubst n r (s :: ys) =
          photonSubst n r [s] ++ photonSubst n r ys := fun ys => by simp [photonSubst]
      rw [hsplit, fval_append, ih', show s :: xs = [s] ++ xs from rfl, fval_append]
      by_cases h0 : s.1 = 0
      · simp [photonSubst, fval, h0]
      · rw [photonSubst_single_of_labelFree n r s (h s List.mem_cons_self h0)]

variable {Γ : CutGraph nf}

/-- **[R.15a.3.E.h2w57] Chain matrices as products of `fval`s** (gluon-free term, `dir = 0`, the
momenta mode or a fixed photon slot): the chain matrix is the product of the naive values of the
photon-substituted chain factors. -/
theorem chainMatMD_eq_prod_fval (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0) (η : ℝ) (d : ℂ)
    (hg : ∀ h, Γ.g.field h ≠ .gluon) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) (ρ : Option (Fin 4)) (hcase : pm = .momenta ∨ ρ ≠ none) :
    chainMatMD t H η d pm hs μT ρ =
      ((chainElemsD t H η pm hs []).map fun e => fval (optSubst Γ.g.nH ρ e)).prod := by
  rw [chainMatMD_eq_of_noGluon t H η d pm hs μT ρ hg]
  have hph : ∀ a, labelFree [a] = true → photonAtomOK Γ.g.nH a = true := fun a ha => by
    cases a <;> simp_all [labelFree, photonAtomOK]
  have hM : AtomsOK (photonAtomOK Γ.g.nH) (chainLineD t H η pm hs []) :=
    atomsOK_chainLineD t hd η pm hs _ hph fun _ => by simp [photonAtomOK]
  have hLF : ∀ s ∈ optSubst Γ.g.nH ρ (chainLineD t H η pm hs []), s.1 ≠ 0 →
      labelFree s.2 = true := by
    cases ρ with
    | none =>
      rcases hcase with rfl | h
      · exact (atomsOK_labelFree_iff _).1
          (atomsOK_chainLineD t hd η _ hs _ (fun _ h => h) (fun h => by cases h))
      · exact absurd rfl h
    | some r => exact labelFree_photonSubst r hM
  have key : flatMatD H d (optSubst Γ.g.nH ρ (chainLineD t H η pm hs [])) =
      ((chainElemsD t H η pm hs []).map fun e => fval (optSubst Γ.g.nH ρ e)).prod := by
    rw [flatMatD_eq_fval H d _ hLF, chainLineD]
    simp only [List.map_nil, List.prod_nil, fsmul_one', optSubst_foldr, fval_foldr_fmul,
      List.map_map, Function.comp_def]
  cases ρ <;> exact key

/-- **[R.15a.3.E.h2w58]** A target line does not depend on the hard split. -/
theorem quarkLineD_congr_of_tgt (t : Term Γ) (H H' : HardSplit Γ) (η : ℝ) (ho : Fin Γ.g.nH)
    (h : Γ.g.kind (Γ.g.vtx ho) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) = .target) :
    quarkLineD t H η ho = quarkLineD t H' η ho := by
  rcases h with hh | hh <;> simp [quarkLineD, hh]

/-- **[R.15a.3.E.h2w58]** The counterterm line of a vertex that is not a `ctQuark` vertex does not
depend on the hard split. -/
theorem ctVertexLineD_congr (t : Term Γ) (H H' : HardSplit Γ) (pm : PhotonMode) (ho : Fin Γ.g.nH)
    (h : ∀ a b, Γ.g.kind (Γ.g.vtx ho) ≠ .ctQuark a b) :
    ctVertexLineD t H pm ho = ctVertexLineD t H' pm ho := by
  unfold ctVertexLineD
  cases hk : Γ.g.kind (Γ.g.vtx ho) <;> first | rfl | exact absurd hk (h _ _)

/-- **[R.15a.3.E.h2w59]** Without a gluon choice, the vertex line of a non-current vertex is
empty (the `hV` of [R.15a.3.E.h2w53]). -/
theorem vertexLineD_nil_of_not_current (t : Term Γ) (pm : PhotonMode) (v : Fin Γ.g.nV)
    (h : ∀ f, Γ.g.kind v ≠ .current f) : vertexLineD t pm [] v = [] := by
  unfold vertexLineD
  cases hk : Γ.g.kind v <;> first | exact absurd hk (h _) | (rcases hf : findField Γ v .gluon 0 with _ | hg <;> simp [fsmul])

/-- **[R.15a.3.E.h2w59]** At `dir = 0` the counterterm line of a `ctQuark` vertex is label-free. -/
theorem ctVertexLineD_labelFree_of_ctQuark (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0)
    (pm : PhotonMode) (ho : Fin Γ.g.nH) {a : Fin nf} {b : ℕ}
    (hk : Γ.g.kind (Γ.g.vtx ho) = .ctQuark a b) :
    ∀ s ∈ ctVertexLineD t H pm ho, s.1 ≠ 0 → labelFree s.2 = true := by
  intro s hs hn
  simp only [ctVertexLineD, hk, fsmul, momLine, List.map_cons, List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rfl
  · exact (hn (by simp [hd, ltCoeff_dir_zero])).elim

/-- **[R.15a.3.E.h2w60] The uncut line and its `ctQuark` vertex inside a chain product**
([R.15a.3.E.h2w53] with the photon substitution, which fixes both factors at `dir = 0`). -/
theorem fval_optSubst_pair_mul (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (hd : H.dir = 0) (pm : PhotonMode) (ρ : Option (Fin 4)) (ho : Fin Γ.g.nH) {a : Fin nf} {b : ℕ}
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hk : Γ.g.kind (Γ.g.vtx ho) = .ctQuark a b)
    (hlsq : H.lsq = 0) (hs : sqD (Term.base k R) H ho ≠ 0) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    fval (optSubst Γ.g.nH ρ (quarkLineD (Term.base k R) H 0 ho)) *
        (fval (optSubst Γ.g.nH ρ (vertexLineD (Term.base k R) pm [] (Γ.g.vtx ho) ++
          ctVertexLineD (Term.base k R) H pm ho)) * X) =
      (Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I *
        Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I) • X := by
  have hV : vertexLineD (Term.base k R) pm [] (Γ.g.vtx ho) = [] :=
    vertexLineD_nil_of_not_current _ pm _ fun f => by rw [hk]; simp
  rw [fval_optSubst_of_labelFree _ _ _ (quarkLineD_labelFree_of_dir_zero _ hd 0 ho),
    fval_optSubst_of_labelFree _ _ _ (by
      rw [hV, List.nil_append]; exact ctVertexLineD_labelFree_of_ctQuark _ hd pm ho hk),
    ← mul_assoc, fval_quarkLineD_mul_ctQuark_base k R H pm [] ho h2 hcut hk hV hlsq hs, smul_mul_assoc,
    one_mul]

/-- **[R.15a.3.E.h2w64] Mirror of [R.15a.3.E.h2w52] for a base term:** a `ctQuark` vertex at the
start `vtx h₁` of the next line, followed by the uncut line `h₀` whose momentum it carries
(`hmom`, conservation at the two-valent vertex), has value `i_s(h₁) · i_s(h₀) · 1` off `p² = 0`. -/
theorem fval_ctQuark_mul_quarkLineD_base (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h₁ ho : Fin Γ.g.nH)
    {a : Fin nf} {b : ℕ}
    (h1 : Γ.g.kind (Γ.g.vtx ho) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hk : Γ.g.kind (Γ.g.vtx h₁) = .ctQuark a b)
    (hV : vertexLineD (Term.base k R) pm ch (Γ.g.vtx h₁) = []) (hlsq : H.lsq = 0)
    (hmom : (Term.base k R).vertexMom h₁ H.loops = (Term.base k R).propMom ho H.loops)
    (hs : sqD (Term.base k R) H ho ≠ 0) :
    fval (vertexLineD (Term.base k R) pm ch (Γ.g.vtx h₁) ++ ctVertexLineD (Term.base k R) H pm h₁) *
        fval (quarkLineD (Term.base k R) H 0 ho) =
      (Chain.sideConj (Γ.side (Γ.g.vtx h₁)) Complex.I *
        Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  have hD0 : Model.SM.feynmanDenom (Γ.side (Γ.g.vtx ho)) (sqD (Term.base k R) H ho) 0 =
      sqD (Term.base k R) H ho := by
    simp [Model.SM.feynmanDenom]
  have hsq : sqD (Term.base k R) H ho = (LC.dot ((Term.base k R).propMom ho H.loops)
      ((Term.base k R).propMom ho H.loops) : ℂ) := by
    simp [sqD, hlsq]
  have hm1 : fval (matLine (1 : Matrix (Fin 4) (Fin 4) ℂ)) = 1 := by
    simp [matLine, fval_fone]
  have hi : ∀ x, (Term.base k R).ins x = 1 := fun _ => rfl
  rw [hV, List.nil_append, fval_ctVertexLineD_ctQuark _ H pm h₁ hk,
    fval_quarkLineD_uncut _ H 0 ho h1 h2 hcut rfl, hi, hi, hm1, hmom, hD0, one_mul, mul_one,
    smul_mul_smul_comm, DiracModel4.slash_mul_self, g_cvec, ← hsq, smul_smul]
  refine congrArg (· • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ?_
  field_simp

/-- **[R.15a.3.E.h2w64]** [R.15a.3.E.h2w64] inside a chain product, with the photon
substitution. -/
theorem fval_optSubst_pair_mul' (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (hd : H.dir = 0) (pm : PhotonMode) (ρ : Option (Fin 4)) (h₁ ho : Fin Γ.g.nH)
    {a : Fin nf} {b : ℕ}
    (h1 : Γ.g.kind (Γ.g.vtx ho) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) ≠ .target)
    (hcut : Canon.isCut Γ ho = false) (hk : Γ.g.kind (Γ.g.vtx h₁) = .ctQuark a b)
    (hlsq : H.lsq = 0)
    (hmom : (Term.base k R).vertexMom h₁ H.loops = (Term.base k R).propMom ho H.loops)
    (hs : sqD (Term.base k R) H ho ≠ 0) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    fval (optSubst Γ.g.nH ρ (vertexLineD (Term.base k R) pm [] (Γ.g.vtx h₁) ++
          ctVertexLineD (Term.base k R) H pm h₁)) *
        (fval (optSubst Γ.g.nH ρ (quarkLineD (Term.base k R) H 0 ho)) * X) =
      (Chain.sideConj (Γ.side (Γ.g.vtx h₁)) Complex.I *
        Chain.sideConj (Γ.side (Γ.g.vtx ho)) Complex.I) • X := by
  have hV : vertexLineD (Term.base k R) pm [] (Γ.g.vtx h₁) = [] :=
    vertexLineD_nil_of_not_current _ pm _ fun f => by rw [hk]; simp
  rw [fval_optSubst_of_labelFree _ _ _ (quarkLineD_labelFree_of_dir_zero _ hd 0 ho),
    fval_optSubst_of_labelFree _ _ _ (by
      rw [hV, List.nil_append]; exact ctVertexLineD_labelFree_of_ctQuark _ hd pm h₁ hk),
    ← mul_assoc, fval_ctQuark_mul_quarkLineD_base k R H pm [] h₁ ho h1 h2 hcut hk hV hlsq hmom hs,
    smul_mul_assoc, one_mul]

/-- **[R.15a.3.E.h2w61] Several-chain amplitudes agree when the chain matrices do** (in the
photon modes used when no chain carries both photon vertices). -/
theorem multiChainAmpD_congr (t : Term Γ) (H H' : HardSplit Γ) (η : ℝ) (d : ℂ)
    (hss : List (List (Fin Γ.g.nH))) (σ : Assign Γ)
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ) hs)) = false)
    (hc : ∀ hs ∈ hss, ∀ pm μT ρ, (pm = .momenta ∨ ρ ≠ none) →
      chainMatMD t H η d pm hs μT ρ = chainMatMD t H' η d pm hs μT ρ) :
    multiChainAmpD t H η d hss σ = multiChainAmpD t H' η d hss σ := by
  have hm : ∀ (r : Fin 4) (μT : Fin Γ.g.nH → Fin 4),
      (hss.map fun hs => chainEntryD (chainMatMD t H η d .metric hs μT (some r)) σ hs) =
        hss.map fun hs => chainEntryD (chainMatMD t H' η d .metric hs μT (some r)) σ hs :=
    fun r μT => List.map_congr_left fun hs hh => by rw [hc hs hh _ _ _ (Or.inr (by simp))]
  have hq : ∀ μT : Fin Γ.g.nH → Fin 4,
      (hss.map fun hs => chainEntryD (chainMatMD t H η d .momenta hs μT none) σ hs) =
        hss.map fun hs => chainEntryD (chainMatMD t H' η d .momenta hs μT none) σ hs :=
    fun μT => List.map_congr_left fun hs hh => by rw [hc hs hh _ _ _ (Or.inl rfl)]
  simp only [multiChainAmpD, hp, Bool.false_eq_true, ↓reduceIte, hm, hq]

/-- **[R.15a.3.E.h2w62] Propagator-free form of a several-chain pre-integrand**: if the chain
matrices at `η = 0` agree for any two hard loop momenta off a set `Z`, the `η = 0` pre-integrand off
`Z` is `Σ_σ K σ · targetFactor σ L` with `K` independent of `L`. -/
theorem preIntegrandD_eq_sum_targetFactor {Γ₀ : CutGraph nf} (u : Term Γ₀) (dir : Fin Γ₀.g.loops → ℤ)
    (lsq : ℝ) (ex : Bool) (d : ℂ) (hss : List (List (Fin Γ₀.g.nH))) (vT : Fin Γ₀.g.nV)
    (hpdf : u.kin.pdf = none) (hoc : openChain u = none) (hch : openChains u = some hss)
    (hT : (List.finRange Γ₀.g.nV).find? (fun v => Γ₀.g.kind v == .target) = some vT)
    (hf : u.factorTerm = u)
    (hp : hss.any (fun hs => decide (2 ≤ photonCount (Γ := Γ₀) hs)) = false)
    (Z : Set (FullLoop Γ₀))
    (hc : ∀ L ∉ Z, ∀ L' ∉ Z, ∀ hs ∈ hss, ∀ pm μT ρ, (pm = .momenta ∨ ρ ≠ none) →
      chainMatMD u ⟨dir, L, lsq, ex⟩ 0 d pm hs μT ρ = chainMatMD u ⟨dir, L', lsq, ex⟩ 0 d pm hs μT ρ) :
    ∃ K : Assign Γ₀ → ℂ, ∀ L ∉ Z, preIntegrandD u ⟨dir, L, lsq, ex⟩ 0 d =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ₀ => tgtSpinOnly σ),
        K σ * targetFactor u σ L vT := by
  by_cases hZ : ∃ L', L' ∉ Z
  · obtain ⟨L', hL'⟩ := hZ
    refine ⟨fun σ => 1 / ((Nat.factorial Γ₀.g.nV : ℂ) * (Nat.factorial Γ₀.g.nH : ℂ)) *
      (1 / (4 * Real.pi : ℂ)) * (-1 : ℂ) ^ closedFermionLoops (Γ := Γ₀) * colorFactorD u σ *
        multiChainAmpD u ⟨dir, L', lsq, ex⟩ 0 d hss σ, fun L hL => ?_⟩
    rw [preIntegrandD_eq_MCD u _ 0 d hpdf hoc]
    unfold preIntegrandMCD
    rw [hch, hT]
    simp only [hf, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [multiChainAmpD_congr u _ ⟨dir, L', lsq, ex⟩ 0 d hss σ hp (hc L hL L' hL')]
    ring
  · exact ⟨0, fun L hL => (hZ ⟨L, hL⟩).elim⟩

end DISFact.CtGraphs
