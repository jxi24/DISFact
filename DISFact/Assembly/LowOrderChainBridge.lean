import DISFact.Assembly.LowOrderChainDirac

/-!
# The four-dimensional bridge for unprojected low-order terms

The contracted quark paths from [R.15c.1.h258] give the chain matrices at the photon basis
vectors. Each side has one current, so the product of the chain entries is linear in each
photon vector. This identifies the graph-side Dirac sum with [R.15c.1.h237].
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

/-- **[R.15c.1.h259]** The ordered path matrices multiply to the quark line and vertex
blocks of [R.15c.1.h174]. -/
theorem chainPathMatrices_prod (P V : Fin Γ.g.nH → Matrix (Fin 4) (Fin 4) ℂ)
    (p : Fin Γ.g.nH) (ps : List (Fin Γ.g.nH)) :
    (chainPathMatrices P V p ps).prod =
      (ps.reverse.map fun q => P q * V q).prod * P p := by
  induction ps generalizing p with
  | nil => simp [chainPathMatrices]
  | cons q qs ih =>
    simp only [chainPathMatrices, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      ih, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.prod_cons]
    simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc]

open Chain in
/-- **[R.15c.1.h259]** At photon basis vectors, a chain's ordered matrix product is the
matrix [R.15c.1.h174] with its target gluon entries. -/
theorem chainPathMatrices_prod_eq_chainMat4 (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4)
    (p : Fin Γ.g.nH) (ps : List (Fin Γ.g.nH))
    (hnt : ∀ q ∈ ps, Γ.g.kind (Γ.g.vtx q) ≠ .target) :
    (chainPathMatrices (quarkLineMat t ℓ η)
      (fun q => chainVtxMat t (liftSpin σ (fun g => spinOf σ (Γ.g.pair g))) ρL ρR (Γ.g.vtx q))
      p ps).prod =
      chainMat4 t ℓ η ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ)))
        p ps (basisSlot ρL) (basisSlot ρR) := by
  rw [chainPathMatrices_prod, chainMat4]
  congr 1
  refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
  let v := Γ.g.vtx q
  have hvt : Γ.g.kind v ≠ .target := hnt q (List.mem_reverse.mp hq)
  let x : ℕ → Fin 4 → ℂ := fun _ => if Γ.side v then basisSlot ρL else basisSlot ρR
  let ch := (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))
  change quarkLineMat t ℓ η q * chainVtxMat t _ ρL ρR v =
    quarkLineMat t ℓ η q * fval0 x (vertexLineD t .metric ch v)
  congr 1
  obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk hvt
  · rw [fval0_vertexLineD_current x t .metric ch hf]
    cases hs : Γ.side v <;> simp [chainVtxMat, hf, x, hs]
  · obtain ⟨g, hgv, hgf, hslot⟩ := findField_gluon_of_qqg hD hf
    have hgt : Γ.g.kind (Γ.g.vtx g) ≠ .target := hgv ▸ hvt
    have hsp : isSpinful (Γ.g.field g) = true := by simp [hgf, isSpinful]
    obtain ⟨r, hr⟩ := find_tgtGluonEntry_of_chain_end hD hk (spinOf σ) hgf hgt
    rw [fval0_vertexLineD_qqg x t .metric ch hf hslot hr]
    simp [chainVtxMat, hf, hslot, spinOf, liftSpin, hgt, spin4_ofSpin4 _ hsp, fval0, fsum, wordEnv,
      Atom.vecOf, rules_γ]

open Chain in
/-- **[R.15c.1.h260]** The entry of the ordered quark chain with its two photon vectors
and fixed target labels. -/
noncomputable def openChainMat4Entry (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    (u v : Fin 4 → ℂ) : List (Fin Γ.g.nH) → ℂ
  | [] => 0
  | p :: ps => chainEntryD
      (chainMat4 t L η ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))) p ps u v) σ (p :: ps)

open Chain in
/-- **[R.15c.1.h260]** The open-chain spin fibre sum is a product of four-dimensional chain
entries with the left and right photon vectors set to their basis slots. -/
theorem fibreSum_diracBody_eq_openChainMat4Entry (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) (σ : Assign Γ) (hσ : tgtSpinOnly σ) (hc : colorFactorD t σ ≠ 0)
    (L : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    ∑ σ' ∈ Finset.univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBody t σ' L η ρL ρR =
      (hss.map (openChainMat4Entry t σ L η (basisSlot ρL) (basisSlot ρR))).prod := by
  rw [fibreSum_diracBody_openChains hD hk hbub h σ hσ hc]
  refine congrArg List.prod (List.map_congr_left fun qs hqs => ?_)
  obtain ⟨p, rfl, _, _⟩ := openChains_head_quark h hqs
  simp only [openChainPath, openChainMat4Entry]
  rw [chainPathMatrices_prod_eq_chainMat4 hD hk _ _ _ _ _ _ _ _
    (fun q hq => walkQuark_vtx_ne_target hq)]
  simp only [chainEntryD, List.head?_cons, List.getLast?_cons, spinOf]
  rw [List.getLastD_eq_getLast?]

open Chain in
/-- **[R.15c.1.h260]** The metric and momentum flat-line evaluations occurring in
[R.15c.1.h237] both read the chain entry with a common photon vector. -/
theorem chainEntryD_fval0_chainLineD_eq_openChainMat4Entry
    (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1) (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    (pm : PhotonMode) (x : ℕ → Fin 4 → ℂ) (p : Fin Γ.g.nH) (ps : List (Fin Γ.g.nH))
    (hnt : ∀ q ∈ ps, Γ.g.kind (Γ.g.vtx q) ≠ .target) :
    chainEntryD (fval0 x (chainLineD t ⟨0, L, 0, true⟩ η pm (p :: ps)
      ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))))) σ (p :: ps) =
      openChainMat4Entry t σ L η (photonVec t pm x) (photonVec t pm x) (p :: ps) := by
  simp only [openChainMat4Entry]
  rw [fval0_chainLineD, prod_tgtGluonEntry_coeff, one_smul, fval0_chainElemsD _ t rfl,
    chainProd_fval0_eq_chainMat4 t L η _ _ _ _
      (fun q hq => vtxOK_tgtGluonEntries_lowOrder hD hk t (spinOf σ) (hnt q hq))]

/-- **[R.15c.1.h261]** Each side of the cut has exactly one current vertex among all
open-chain tails. -/
theorem openChains_current_side (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {t : Term Γ} {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss) (left : Bool) :
    ∃ q ∈ hss.flatMap List.tail, Γ.side (Γ.g.vtx q) = left ∧
      (∃ f, Γ.g.kind (Γ.g.vtx q) = .current f) ∧
      ∀ r ∈ hss.flatMap List.tail, (∃ f, Γ.g.kind (Γ.g.vtx r) = .current f) →
        Γ.side (Γ.g.vtx r) = left → r = q := by
  obtain ⟨f, f', v, w, _, hphv, hphw, hL, hR, hcur⟩ := hD.currents
  have hside : ∃ u, (∃ a, (Γ.g.kind u).photonFlavor = some a) ∧ Γ.side u = left ∧
      ∀ z b, (Γ.g.kind z).photonFlavor = some b → Γ.side z = left → z = u := by
    cases left
    · refine ⟨w, ⟨f', hphw⟩, hR, fun z b hz hs => (hcur z b hz).resolve_left ?_⟩
      intro he
      simp [he, hL] at hs
    · refine ⟨v, ⟨f, hphv⟩, hL, fun z b hz hs => (hcur z b hz).resolve_right ?_⟩
      intro he
      simp [he, hR] at hs
  obtain ⟨u, ⟨a, ha⟩, hs, hu⟩ := hside
  have hnt : Γ.g.kind u ≠ .target := by intro he; simp [he] at ha
  obtain ⟨_, hinj, _, hcov⟩ := openChains_tails_lowOrder hD hk h
  obtain ⟨q, hq, hqv⟩ := hcov u hnt
  have hqf : ∃ f, Γ.g.kind (Γ.g.vtx q) = .current f := by
    obtain ⟨b, hb | hb⟩ := lowOrder_nonTarget_kind hD hk hnt
    · exact ⟨b, by rwa [hqv]⟩
    · simp [hb] at ha
  refine ⟨q, hq, by rwa [hqv], hqf, fun r hr ⟨b, hb⟩ hrs => hinj r hr q hq ?_⟩
  exact (hu _ b (by simp [hb]) hrs).trans hqv.symm

open Chain in
/-- **[R.15c.1.h262]** The product of all open-chain entries is linear in either photon
vector, since only the chain containing that side's current can read it. -/
theorem prod_openChainMat4Entry_linear (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {t : Term Γ} {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss)
    (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ) (left : Bool) (u w : Fin 4 → ℂ) :
    let E := fun x => openChainMat4Entry t σ L η (if left then x else w) (if left then w else x)
    (hss.map (E u)).prod = ∑ ρ : Fin 4, u ρ * (hss.map (E (basisSlot ρ))).prod := by
  classical
  let E := fun x => openChainMat4Entry t σ L η (if left then x else w) (if left then w else x)
  change (hss.map (E u)).prod = ∑ ρ : Fin 4, u ρ * (hss.map (E (basisSlot ρ))).prod
  let C := hss.flatMap List.tail
  obtain ⟨q, hq, hside, ⟨f, hf⟩, huniq⟩ := openChains_current_side hD hk h left
  obtain ⟨qs, hqs, hq'⟩ := List.mem_flatMap.mp hq
  have hok (r) (hr : r ∈ C) := vtxOK_tgtGluonEntries_lowOrder hD hk t (spinOf σ)
    ((openChains_tails_lowOrder hD hk h).2.2.1 r hr)
  have hopper (r) (hr : r ∈ C) (hne : r ≠ q)
      (hc : ∃ f, Γ.g.kind (Γ.g.vtx r) = .current f) : Γ.side (Γ.g.vtx r) ≠ left :=
    fun he => hne (huniq r hr hc he)
  have hlin : E u qs = ∑ ρ : Fin 4, u ρ * E (basisSlot ρ) qs := by
    obtain ⟨p, rfl, _, _⟩ := openChains_head_quark h hqs
    let ps := walkQuark Γ.g.nH p
    let ch := (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))
    have hnd : ps.Nodup :=
      (List.nodup_cons.mp ((List.nodup_flatten.mp (openChains_flatten_nodup hD hk h)).1 _ hqs)).2
    have hmem (r) (hr : r ∈ ps) : r ∈ C := List.mem_flatMap.mpr ⟨_, hqs, hr⟩
    have hmat : IsLinV (fun x => chainMat4 t L η ch p ps
        (if left then x else w) (if left then w else x)) := by
      cases left
      · exact chainMat4_isLinV_right t L η ch p ps (fun r hr => hok r (hmem r hr))
          hnd hq' hside hf (fun r hr hne hc => Bool.eq_true_of_ne_false (hopper r (hmem r hr) hne hc)) w
      · exact chainMat4_isLinV_left t L η ch p ps (fun r hr => hok r (hmem r hr))
          hnd hq' hside hf (fun r hr hne hc => Bool.eq_false_of_ne_true (hopper r (hmem r hr) hne hc)) w
    have he := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℂ =>
      M (spinOf σ (Γ.g.pair (ps.getLast?.getD p))) (spinOf σ p)) (hmat u)
    simpa only [E, openChainMat4Entry, chainEntryD, List.head?_cons, List.getLast?_cons,
      basisSlot, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, spinOf] using he
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hqs
  have hnd := (openChains_tails_lowOrder hD hk h).1
  simp only [List.flatMap_append, List.flatMap_cons, List.nodup_append] at hnd
  have hconst (ss) (hm : ss ∈ pre ++ post) (x : Fin 4 → ℂ) : E x ss = E 0 ss := by
    have hm' : ss ∈ pre ++ qs :: post := by
      rcases List.mem_append.mp hm with hp | hp
      · exact List.mem_append_left _ hp
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ hp)
    have hnot : q ∉ ss.tail := fun hqt => by
      rcases List.mem_append.mp hm with hp | hp
      · exact hnd.2.2 q (List.mem_flatMap.mpr ⟨ss, hp, hqt⟩) q
          (List.mem_append_left _ hq') rfl
      · exact hnd.2.1.2.2 q hq' q (List.mem_flatMap.mpr ⟨ss, hp, hqt⟩) rfl
    obtain ⟨p, rfl, _, _⟩ := openChains_head_quark h hm'
    simp only [E, openChainMat4Entry, chainMat4]
    refine congrArg (fun M => chainEntryD (M * quarkLineMat t L η p) σ _)
      (congrArg List.prod (List.map_congr_left fun r hr => ?_))
    have hr' := List.mem_reverse.mp hr
    have hmem : r ∈ C := List.mem_flatMap.mpr ⟨_, hm', hr'⟩
    by_cases hcr : ∃ a, Γ.g.kind (Γ.g.vtx r) = .current a
    · have hs := hopper r hmem (fun he => hnot (he ▸ hr')) hcr
      cases left
      · simp [Bool.eq_true_of_ne_false hs]
      · simp [Bool.eq_false_of_ne_true hs]
    · rw [fval0_vertexLineD_qqg_indep t _ (hok r hmem) (fun a ha => hcr ⟨a, ha⟩)]
  have hpre (x) : (pre.map (E x)).prod = (pre.map (E 0)).prod :=
    congrArg List.prod (List.map_congr_left fun ss hm => hconst ss (List.mem_append_left _ hm) x)
  have hpost (x) : (post.map (E x)).prod = (post.map (E 0)).prod :=
    congrArg List.prod (List.map_congr_left fun ss hm => hconst ss (List.mem_append_right _ hm) x)
  simp only [List.map_append, List.prod_append, List.map_cons, List.prod_cons, hpre, hpost]
  rw [hlin, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun ρ _ => by ring

open Chain in
/-- **[R.15c.1.h263]** The graph-side Dirac sum equals the contracted several-chain
amplitude [R.15c.1.h237] at the four-dimensional tree split. -/
theorem diracSum_eq_multiChainAmpD_four (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains t = some hss) (σ : Assign Γ) (hσ : tgtSpinOnly σ) (hc : colorFactorD t σ ≠ 0)
    (L : FullLoop Γ) (η : ℝ) :
    diracSum t σ L η = multiChainAmpD t ⟨0, L, 0, true⟩ η 4 hss σ := by
  let X := fun u v => (hss.map (openChainMat4Entry t σ L η u v)).prod
  have hbil (u v : Fin 4 → ℂ) : X u v =
      ∑ ρL : Fin 4, ∑ ρR : Fin 4, u ρL * v ρR * X (basisSlot ρL) (basisSlot ρR) := by
    have hL := prod_openChainMat4Entry_linear hD hk h σ L η true u v
    change X u v = ∑ ρL : Fin 4, u ρL * X (basisSlot ρL) v at hL
    rw [hL]
    refine Finset.sum_congr rfl fun ρL _ => ?_
    have hR := prod_openChainMat4Entry_linear hD hk h σ L η false v (basisSlot ρL)
    change X (basisSlot ρL) v = ∑ ρR : Fin 4, v ρR * X (basisSlot ρL) (basisSlot ρR) at hR
    rw [hR, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ρR _ => by rw [mul_assoc]
  let ch := (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))
  have hflat (pm : PhotonMode) (x : ℕ → Fin 4 → ℂ) :
      (hss.map fun qs => chainEntryD (fval0 x (chainLineD t ⟨0, L, 0, true⟩ η pm qs ch)) σ qs).prod =
        X (photonVec t pm x) (photonVec t pm x) := by
    refine congrArg List.prod (List.map_congr_left fun qs hqs => ?_)
    obtain ⟨p, rfl, _, _⟩ := openChains_head_quark h hqs
    exact chainEntryD_fval0_chainLineD_eq_openChainMat4Entry hD hk t σ L η pm x _ _
      (fun _ hq => walkQuark_vtx_ne_target hq)
  let x : ℕ → Fin 4 → ℂ := fun _ => 0
  have hmetric (ρ : Fin 4) :
      (hss.map fun qs => chainEntryD (fval0 (Function.update x Γ.g.nH (basisSlot ρ))
        (chainLineD t ⟨0, L, 0, true⟩ η .metric qs ch)) σ qs).prod =
        X (basisSlot ρ) (basisSlot ρ) := by
    simpa only [photonVec, Function.update_self] using hflat .metric (Function.update x Γ.g.nH (basisSlot ρ))
  unfold diracSum
  simp only [fibreSum_diracBody_eq_openChainMat4Entry hD hk hbub h σ hσ hc]
  rw [sum_photonWeight_mul 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i
    (fun ρL ρR => X (basisSlot ρL) (basisSlot ρR)),
    multiChainAmpD_four_lowOrder_contract hD hk t L η h σ x]
  change _ = _ * (∑ ρ : Fin 4, DiracModel4.η ρ *
      (hss.map fun qs => chainEntryD (fval0 (Function.update x Γ.g.nH (basisSlot ρ))
        (chainLineD t ⟨0, L, 0, true⟩ η .metric qs ch)) σ qs).prod) +
    _ * (hss.map fun qs => chainEntryD (fval0 x (chainLineD t ⟨0, L, 0, true⟩ η .momenta qs ch)) σ qs).prod
  rw [hflat .momenta x]
  simp only [hmetric, photonVec, neg_mul, Finset.sum_neg_distrib, mul_neg]
  rw [hbil (cvec t.kin.projectorP) (cvec t.kin.projectorP)]

/-- **[R.15c.1.h264]** When both open-chain extractors apply, the several-chain list is
the singleton containing the chain from [GE.E24]. -/
theorem openChains_eq_single_of_openChain (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    {t : Term Γ} {hss : List (List (Fin Γ.g.nH))} {hs : List (Fin Γ.g.nH)}
    (h : openChains t = some hss) (ho : openChain t = some hs) : hss = [hs] := by
  unfold openChain at ho
  split at ho
  · cases ho
  rename_i vT hvT
  split at ho
  · cases ho
  rename_i p hp
  dsimp only at ho
  split_ifs at ho with hc
  let starts := (hList Γ vT).filter fun q => match Γ.g.field q with
    | .quark _ => true
    | _ => false
  obtain ⟨v, hv⟩ := hD.exists_target
  have he : vT = v := (hv _).mp (by simpa using List.find?_some hvT)
  have ht' : ∀ u, Γ.g.kind u = .target ↔ u = vT := by simpa only [he] using hv
  have hn := target_quark_count_lowOrder hD hk ht'
  change ((hList Γ vT).filter fun q => (Γ.g.field q).quarkLike).length = 2 * starts.length at hn
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  have h2 : ((hList Γ vT).filter fun q => (Γ.g.field q).quarkLike).length = 2 := hc.1.1.1.1.1
  have hlen : starts.length = 1 := by omega
  obtain ⟨q, hq⟩ := List.length_eq_one_iff.mp hlen
  have hpf : ∃ f, Γ.g.field p = .quark f := by
    have hh := List.find?_some hp
    split at hh
    · exact ⟨_, by assumption⟩
    · cases hh
  have hpm : p ∈ starts := by
    obtain ⟨f, hf⟩ := hpf
    simp [starts, hf, List.mem_of_find?_eq_some hp]
  have hqp : q = p := (List.mem_singleton.mp (hq ▸ hpm)).symm
  have hstarts : starts = [p] := hqp ▸ hq
  unfold openChains at h
  rw [hvT] at h
  dsimp only at h
  change (if _ then some (starts.map fun q => q :: walkQuark Γ.g.nH q) else none) = some hss at h
  rw [hstarts] at h
  split_ifs at h
  simpa only [List.map_cons, List.map_nil, Option.some.injEq] using
    (Option.some.inj h).symm.trans (congrArg (fun hs => [hs]) (Option.some.inj ho))

/-- **[R.15c.1.h265]** The four-dimensional tree pre-integrands agree on low-order
unprojected terms covered by the open chains. -/
theorem preIntegrandD_four_eq_of_openChains (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) (t : Term Γ) (hpdf : t.kin.pdf = none) (hpp : t.pairProj = [])
    {hss : List (List (Fin Γ.g.nH))} (h : openChains t = some hss)
    (L : FullLoop Γ) (η : ℝ) :
    preIntegrandD t ⟨0, L, 0, true⟩ η 4 = preIntegrand t L η := by
  classical
  obtain ⟨vT, ht⟩ := hD.exists_target
  have hvT := (ht vT).mpr rfl
  have hfind : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT := by
    cases he : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
    | none => simpa [hvT] using List.find?_eq_none.mp he vT (List.mem_finRange vT)
    | some v => exact congrArg some ((ht v).mp (by simpa using List.find?_some he))
  have hkind (v) : Γ.g.kind v ≠ .ggg ∧ Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost := by
    by_cases hvt : Γ.g.kind v = .target
    · simp [hvt]
    · obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk hvt <;> simp [hf]
  have h' : openChains t.factorTerm = some hss := h
  have hM : preIntegrandMCD t ⟨0, L, 0, true⟩ η 4 = preIntegrand t L η := by
    rw [preIntegrand_eq_colorSplit t hpdf hpp hkind hfind]
    simp only [preIntegrandMCD, h, hfind]
    refine congrArg (fun z : ℂ => _ * z) ?_
    refine Finset.sum_congr rfl fun σ hm => ?_
    by_cases hc : colorFactorD t.factorTerm σ = 0
    · simp [hc]
    · rw [diracSum_eq_multiChainAmpD_four hD hk hbub h' σ (Finset.mem_filter.mp hm).2 hc]
  cases ho : openChain t with
  | none => exact (preIntegrandD_eq_preIntegrandMCD t hpdf ho _ _ _).trans hM
  | some hs =>
    have he := openChains_eq_single_of_openChain hD hk h ho
    have hp : 2 ≤ photonCount (Γ := Γ) hs := by
      have ht' := photonCount_sum_lowOrder hD hk h
      rw [he] at ht'
      simpa using ht'.ge
    have hmem : hs ∈ hss := by simp [he]
    obtain ⟨p, rfl, _, _⟩ := openChains_head_quark h hmem
    have hl : (p :: walkQuark Γ.g.nH p).getLast? = some ((walkQuark Γ.g.nH p).getLastD p) := by
      rw [List.getLast?_cons, List.getLastD_eq_getLast?]
    have hg := (chainGluonReps_nil_lowOrder hD hk (p :: walkQuark Γ.g.nH p)).trans
      (innerGluonReps_nil_lowOrder hD hk).symm
    refine preIntegrandD_four_eq_of_dirac t hpdf ho hfind rfl hl L η fun σ hσ hc => ?_
    rw [diracSum_eq_multiChainAmpD_four hD hk hbub h' σ hσ hc, he]
    exact multiChainAmpD_single _ _ _ _ _ σ hg hp rfl hl

/-- **[R.15c.1.h266]** The colour delta of a quark line can be read at its representative,
independently of which of its half-edges carries a pair projection. -/
theorem lineColor_min_of_quarkLike (hD : Γ.IsDIS) (σ : Assign Γ) (h : Fin Γ.g.nH)
    (hq : (Γ.g.field h).quarkLike) :
    lineColor σ (min h (Γ.g.pair h)) =
      if col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 = col3 (Γ.g.field h) (σ h).2
        then 1 else 0 := by
  have hline (j : Fin Γ.g.nH) (hj : (Γ.g.field j).quarkLike) :
      lineColor σ j =
        if col3 (Γ.g.field j) (σ j).2 = col3 (Γ.g.field (Γ.g.pair j)) (σ (Γ.g.pair j)).2
          then 1 else 0 := by
    unfold lineColor
    split <;> first | rfl | simp_all [FieldKind.quarkLike]
  rcases min_choice h (Γ.g.pair h) with he | he
  · rw [he, hline h hq]
    simp only [eq_comm]
  · have hj : (Γ.g.field (Γ.g.pair h)).quarkLike := by
      rwa [hD.wf.dual, FieldKind.quarkLike_dual]
    rw [he, hline _ hj, Γ.g.pair_invol]

/-- **[R.15c.1.h266]** A quark pair projection supplies the colour deltas of the two
lines it replaces. -/
theorem pairFactor_eq_pairSpinFactor_lineColors (hD : Γ.IsDIS) (t : Term Γ) (σ : Assign Γ)
    (L : FullLoop Γ) (η : ℝ) {hL hR : Fin Γ.g.nH}
    (hqL : (Γ.g.field hL).quarkLike) (hqR : (Γ.g.field hR).quarkLike) :
    pairFactor t σ L η (.quark hL hR) =
      pairSpinFactor t L η (spinOf σ) (pairFlow (.quark hL hR)) *
        (lineColor σ (min hL (Γ.g.pair hL)) * lineColor σ (min hR (Γ.g.pair hR))) := by
  rw [lineColor_min_of_quarkLike hD σ hL hqL, lineColor_min_of_quarkLike hD σ hR hqR]
  exact pairFactor_quark_eq t σ L η hL hR

/-- **[R.15c.1.h267]** The graph-side product for a single quark pair projection contains
the same line colour product as an unprojected term. -/
theorem prod_lineFactor_mul_pairFactor_eq_colorSpin (hD : Γ.IsDIS) (t : Term Γ) (σ : Assign Γ)
    (L : FullLoop Γ) (η : ℝ) {hL hR : Fin Γ.g.nH} (hp : t.pairProj = [.quark hL hR])
    (hqL : (Γ.g.field hL).quarkLike) (hqR : (Γ.g.field hR).quarkLike)
    (hne : hL ≠ hR) (hnp : hL ≠ Γ.g.pair hR) :
    (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
        lineFactor t σ L η h) * pairFactor t σ L η (.quark hL hR) =
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineColor σ h) *
        ((∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
          lineFactor t σ L η h) *
          pairSpinFactor t L η (spinOf σ) (pairFlow (.quark hL hR))) := by
  classical
  let rep : Fin Γ.g.nH → Fin Γ.g.nH := fun h => min h (Γ.g.pair h)
  let R := Finset.univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h
  let S := R.filter fun h => h ∉ pairEdges t
  have hlt (h) : rep h < Γ.g.pair (rep h) := by
    rcases lt_or_gt_of_ne (Ne.symm (hD.wf.no_external h)) with he | he
    · simpa [rep, min_eq_left he.le] using he
    · simpa [rep, min_eq_right he.le, Γ.g.pair_invol] using he
  have hrep {x : Fin Γ.g.nH} (hx : x < Γ.g.pair x) (h) :
      x = h ∨ x = Γ.g.pair h ↔ x = rep h := by
    constructor
    · rintro (rfl | rfl)
      · exact (min_eq_left hx.le).symm
      · have he : Γ.g.pair h < h := by simpa only [Γ.g.pair_invol] using hx
        exact (min_eq_right he.le).symm
    · intro he
      rcases min_choice h (Γ.g.pair h) with hmin | hmin
      · exact Or.inl (he.trans hmin)
      · exact Or.inr (he.trans hmin)
  have hsep : rep hL ≠ rep hR := by
    intro he
    change min hL (Γ.g.pair hL) = min hR (Γ.g.pair hR) at he
    rcases min_choice hL (Γ.g.pair hL) with hminL | hminL <;>
      rcases min_choice hR (Γ.g.pair hR) with hminR | hminR <;> rw [hminL, hminR] at he
    · exact hne he
    · exact hnp he
    · exact hnp (by simpa only [Γ.g.pair_invol] using congrArg Γ.g.pair he)
    · exact hne (Function.Involutive.injective Γ.g.pair_invol he)
  have hremoved : R.filter (fun h => h ∈ pairEdges t) = {rep hL, rep hR} := by
    ext h
    simp only [R, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, pairEdges, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨hh, hm⟩
      rcases hm with he | he | he | he
      · exact Or.inl ((hrep hh hL).mp (Or.inl he))
      · exact Or.inl ((hrep hh hL).mp (Or.inr he))
      · exact Or.inr ((hrep hh hR).mp (Or.inl he))
      · exact Or.inr ((hrep hh hR).mp (Or.inr he))
    · rintro (rfl | rfl)
      · exact ⟨hlt _, ((hrep (hlt _) hL).mpr rfl).imp_right Or.inl⟩
      · exact ⟨hlt _, Or.inr (Or.inr ((hrep (hlt _) hR).mpr rfl))⟩
  have hcolor : ∏ h ∈ R, lineColor σ h =
      (lineColor σ (rep hL) * lineColor σ (rep hR)) * ∏ h ∈ S, lineColor σ h := by
    rw [← Finset.prod_filter_mul_prod_filter_not R (fun h => h ∈ pairEdges t), hremoved,
      Finset.prod_insert (by simpa using hsep), Finset.prod_singleton]
  have hs : (Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t)) = S :=
    (Finset.filter_filter _ _ _).symm
  rw [hs, pairFactor_eq_pairSpinFactor_lineColors hD t σ L η hqL hqR]
  change _ = (∏ h ∈ R, lineColor σ h) * _
  rw [hcolor]
  conv_lhs =>
    rw [← Finset.prod_congr rfl (fun h _ => lineFactor_mul_lineColor t σ L η h),
      Finset.prod_mul_distrib]
  ring

/-- **[R.15c.1.h268]** The Dirac body for a single quark projection, with its two ordinary
line factors replaced by the spin part of the projection. -/
noncomputable def diracBodyPair (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    (ρL ρR : Fin 4) (p : PairProj Γ) : ℂ :=
  (∏ v, vertexDirac t σ L ρL ρR v) *
    (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t),
      lineFactor t σ L η h) * pairSpinFactor t L η (spinOf σ) (pairFlow p)

/-- **[R.15c.1.h268]** The projected Dirac sum over the fibre of a target spin assignment. -/
noncomputable def diracSumPair (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    (p : PairProj Γ) : ℂ :=
  ∑ ρL : Fin 4, ∑ ρR : Fin 4, photonWeight 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i ρL ρR *
    ∑ σ' ∈ Finset.univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBodyPair t σ' L η ρL ρR p

/-- **[R.15c.1.h268]** The colour and spin split of [R.15c.1.h142] for one quark projection
on distinct quark lines. -/
theorem preIntegrand_eq_colorSplit_pair (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (t : Term Γ) (hpdf : t.kin.pdf = none) {hL hR : Fin Γ.g.nH} (hp : t.pairProj = [.quark hL hR])
    (hqL : (Γ.g.field hL).quarkLike) (hqR : (Γ.g.field hR).quarkLike)
    (hne : hL ≠ hR) (hnp : hL ≠ Γ.g.pair hR) {vT : Fin Γ.g.nV}
    (hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (L : FullLoop Γ) (η : ℝ) :
    preIntegrand t L η =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t σ L vT *
            diracSumPair t.factorTerm σ L η (.quark hL hR) := by
  let u := t.factorTerm
  have hpu : u.pairProj = [.quark hL hR] := hp
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have hknd (v) : Γ.g.kind v ≠ .ggg ∧ Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost := by
    by_cases he : Γ.g.kind v = .target
    · simp [he]
    · obtain ⟨f, hf | hf⟩ := lowOrder_nonTarget_kind hD hk he <;> simp [hf]
  let A := Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges u)
  have hbody (ρL ρR) (σ : Assign Γ) :
      (∏ v, vertexFactor u σ L ρL ρR v) * (∏ h ∈ A, lineFactor u σ L η h) *
        pairFactor u σ L η (.quark hL hR) * targetFactor t σ L vT =
      colorFactorD u (tgtProj σ) * targetFactor t (tgtProj σ) L vT *
        diracBodyPair u σ L η ρL ρR (.quark hL hR) := by
    rw [colorFactorD_tgtProj, targetFactor_tgtProj t σ L hT, colorFactorD_eq_vertexLine,
      Finset.prod_congr rfl (fun v _ => vertexFactor_eq_mul u σ L ρL ρR v (hknd v)),
      Finset.prod_mul_distrib, mul_assoc ((∏ v, vertexDirac u σ L ρL ρR v) * ∏ v, vertexColor u σ v),
      prod_lineFactor_mul_pairFactor_eq_colorSpin hD u σ L η hpu hqL hqR hne hnp, diracBodyPair]
    ring
  have hfib (ρL ρR) :
      (∑ σ : Assign Γ, (∏ v, vertexFactor u σ L ρL ρR v) * (∏ h ∈ A, lineFactor u σ L η h) *
        pairFactor u σ L η (.quark hL hR) * targetFactor t σ L vT) =
      ∑ τ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD u τ * targetFactor t τ L vT *
          ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtProj σ = τ),
            diracBodyPair u σ L η ρL ρR (.quark hL hR) := by
    rw [Finset.sum_congr rfl (fun σ _ => hbody ρL ρR σ),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ)) (g := tgtProj)
        (fun σ _ => by simpa using tgtSpinOnly_tgtProj σ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.mp hσ).2]
  have hpdu : u.kin.pdf = none := hpdf
  simp only [u, A] at hpu hpdu hfib
  unfold preIntegrand
  simp only [hpdu, hvT, hpu, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  congr 1
  simp only [hfib, diracSumPair, Finset.mul_sum]
  conv_lhs => enter [2, ρL]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρL _ =>
    Finset.sum_congr rfl fun ρR _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **[R.15c.1.h269]** In the projected Dirac body the chain product omits precisely the
ordinary line factors on the projected edges. The gluon factors are untouched by a quark
projection. -/
theorem diracBodyPair_openChains (hD : Γ.IsDIS) (hk : Γ.g.gPower ≤ 1)
    (hbub : ¬ Γ.g.PhotonBubble) {t : Term Γ} {hss : List (List (Fin Γ.g.nH))}
    (h : openChains {t with pairProj := []} = some hss)
    {hL hR : Fin Γ.g.nH} (hp : t.pairProj = [.quark hL hR])
    (hqL : (Γ.g.field hL).quarkLike) (hqR : (Γ.g.field hR).quarkLike)
    (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    diracBodyPair t σ L η ρL ρR (.quark hL hR) =
      ((hss.flatMap List.tail).map fun q => vertexDirac t σ L ρL ρR (Γ.g.vtx q)).prod *
        (((hss.flatten.filter fun q => min q (Γ.g.pair q) ∉ pairEdges t).map fun q =>
            quarkLineMat t L η q (spinOf σ (Γ.g.pair q)) (spinOf σ q) *
              lineColor σ (min q (Γ.g.pair q))).prod *
          ∏ x ∈ Finset.univ.filter (fun x : Fin Γ.g.nH => x < Γ.g.pair x ∧
            Γ.g.field x = .gluon), lineFactor t σ L η x) *
        pairSpinFactor t L η (spinOf σ) (pairFlow (.quark hL hR)) := by
  classical
  obtain ⟨vT, hT⟩ := hD.exists_target
  have hvT : Γ.g.kind vT = .target := (hT vT).mpr rfl
  have hv : vertexDirac t σ L ρL ρR vT = 1 := by simp [vertexDirac, hvT]
  have hng (x : Fin Γ.g.nH) (hg : Γ.g.field x = .gluon) : x ∉ pairEdges t := by
    have hqLp : (Γ.g.field (Γ.g.pair hL)).quarkLike := by
      simpa [hD.wf.dual, FieldKind.quarkLike_dual] using hqL
    have hqRp : (Γ.g.field (Γ.g.pair hR)).quarkLike := by
      simpa [hD.wf.dual, FieldKind.quarkLike_dual] using hqR
    simp only [pairEdges, hp, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl) <;> simp_all [FieldKind.quarkLike]
  unfold diracBodyPair
  rw [prod_vertices_openChains hD hk h hvT, hv, one_mul, ← Finset.filter_filter,
    Finset.prod_filter, prod_lines_openChains hD hk hbub h]
  congr 1
  congr 1
  rw [List.prod_map_ite, List.map_const', List.prod_replicate, one_pow, mul_one]
  congr 1
  · refine congrArg List.prod (List.map_congr_left fun q hq => ?_)
    obtain ⟨f, hf⟩ := openChains_flatten_quark h (List.mem_filter.mp hq).1
    exact lineFactor_quark_of_pair hD t σ L η hf (min_choice q (Γ.g.pair q))
  · exact Finset.prod_congr rfl fun x hx => ite_eq_left (hng x (Finset.mem_filter.mp hx).2.2)

/-- **[R.15c.1.h270]** Closing the hard path with the minus projector contracts it to a
trace. The outer path contains the plus projector and retains its two target spin indices.
The list of delta labels includes the off-target ends of the target gluon lines. -/
theorem sum_freeSet_projected_paths {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s₀ μ : ι → Fin 4) (gl : List ι) (e : ι)
    (hard : List (Matrix (Fin 4) (Fin 4) ℂ)) (cs : List ι) (outer : PathData ι)
    (hnd : (e :: (gl ++ (cs ++ outer.cs))).Nodup)
    (hh : cs.length + 1 = (hard ++ [((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))]).length)
    (ho : outer.cs.length + 1 = outer.Ms.length) :
    (∑ s ∈ freeSet s₀ (e :: (gl ++ (cs ++ outer.cs))).toFinset,
      (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod *
        (pathProd s (hard ++ [((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))]) cs (s e) (s e) *
          pathProd s outer.Ms outer.cs outer.a outer.b)) =
      Matrix.trace (hard.prod * ((1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩))) *
        outer.Ms.prod outer.a outer.b := by
  let gm := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩)
  let F := (gl ++ (cs ++ outer.cs)).toFinset
  have heF : e ∉ F := by
    simpa [F] using (List.nodup_cons.mp hnd).1
  rw [List.toFinset_cons, sum_freeSet_erase s₀ (Finset.mem_insert_self e F),
    Finset.erase_insert heF, Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  let p : PathData ι := ⟨hard ++ [gm], cs, a, a⟩
  have hlen : ∀ q ∈ [p, outer], q.cs.length + 1 = q.Ms.length := by
    intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact hh
    · exact ho
  have hpaths := sum_freeSet_deltas_prod_pathProd μ gl [p, outer] s₀
    (by simpa [p] using (List.nodup_cons.mp hnd).2) hlen
  have hgl : e ∉ gl := fun hg => heF (by simp [F, hg])
  have hcs : e ∉ cs := fun hc => heF (by simp [F, hc])
  have houter : e ∉ outer.cs := fun hc => heF (by simp [F, hc])
  have hδ (s : ι → Fin 4) :
      (gl.map fun g => if Function.update s e a g = μ g then (1 : ℂ) else 0).prod =
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod := by
    refine congrArg List.prod (List.map_congr_left fun g hg => ?_)
    have hne : g ≠ e := fun h => hgl (h ▸ hg)
    rw [Function.update_of_ne hne]
  simpa only [p, gm, Function.update_self, hδ, pathProd_update _ _ _ _ _ _ _ hcs,
    pathProd_update _ _ _ _ _ _ _ houter, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, List.prod_append, mul_one] using hpaths

end GE

end DISFact
