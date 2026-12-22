import DISFact.Graphs.BridgeGggOne

/-!
# `preIntegrandGD` at `d = 4` is the four-dimensional pre-integrand (B85 (A), [GE.15.g8])

For one target-fed three-gluon vertex [GE.15.g6], with the inner gluon line in Feynman gauge, cut,
or marked: [GE.E26g] at `d = 4` and the tree split equals [GE.E13]. The example graph is in
BridgeGggExample.lean [GE.15.g9].
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

variable {h0 : Fin Γ.g.nH} {vT vG : Fin Γ.g.nV} {gV : Fin Γ.g.nH} {e : Fin 3 → Fin Γ.g.nH}
  {tl : List (Fin Γ.g.nH)} {hL hR : Fin Γ.g.nH}

/-- **[GE.15.g8] Vertex shapes** of a chain after the contraction [GE.E24g2]: a `current f` vertex,
or a `qqg f` vertex whose gluon end is a line of single slashed vectors [GE.15.g5]. -/
def VtxG (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (v : Fin Γ.g.nV) : Prop :=
  (∃ f, Γ.g.kind v = .current f) ∨
    ∃ (f : Fin nf) (hg r : Fin Γ.g.nH) (c : ℂ) (e1 e2 : GEnd)
      (ts : List (Chain.FTerm (Fin 4 → ℂ))), Γ.g.kind v = .qqg f ∧
      findField Γ v .gluon 0 = some hg ∧
      ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) = some (r, (c, e1, e2)) ∧
      (if (r == hg) = true then e1 else e2) = .lin ts ∧ GoodEnd ts

open Chain in
/-- **[GE.15.g8]** At such a vertex only the metric photon mode contributes a Lorentz label
([R.15c.1.h217]). -/
theorem vertexLineD_labelCount_of_vtxG (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} (hv : VtxG ch v) :
    ∀ w ∈ vertexLineD t pm ch v, w.1 ≠ 0 → ltCount w.2 = 0 ∧ ∀ a,
      labelCount a w.2 =
        match pm, Γ.g.kind v with
        | .metric, .current _ => if a = Γ.g.nH then 1 else 0
        | _, _ => 0 := by
  intro w hw hn
  rcases hv with ⟨f, hf⟩ | ⟨f, hg, r, c, e1, e2, ts, hf, hgl, hfind, hend, hts⟩
  · cases pm <;>
      simp only [vertexLineD, hf, fsmul, List.map_cons, List.map_nil, List.mem_singleton] at hw <;>
      subst w <;> simp [hf, ltCount, labelCount, Atom.isLT, Atom.hasLabel, @eq_comm _ Γ.g.nH]
  · simp only [vertexLineD, hf, hgl, hfind, hend, fsmul, List.mem_map] at hw
    obtain ⟨u, hu, rfl⟩ := hw
    rcases hts u hu with ⟨y, hy⟩ | ⟨-, hy⟩
    · cases pm <;> simp [hf, hy, ltCount, labelCount, Atom.isLT, Atom.hasLabel]
    · exact absurd (by simp [hy]) hn

open Chain in
/-- **[GE.15.g8]** [R.15c.1.h221] for the vertex shapes [GE.15.g8]. -/
theorem chainLineD_labelCount_vtxG (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hok : ∀ ho ∈ rest, VtxG ch (Γ.g.vtx ho)) :
    ∀ w ∈ chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest) ch, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 =
        (rest.map fun ho => match pm, Γ.g.kind (Γ.g.vtx ho) with
          | .metric, .current _ => if a = Γ.g.nH then 1 else 0
          | _, _ => 0).sum := by
  classical
  let H : HardSplit Γ := ⟨0, L, 0, true⟩
  let vc : Fin Γ.g.nH → ℕ → ℕ := fun ho a => match pm, Γ.g.kind (Γ.g.vtx ho) with
    | .metric, .current _ => if a = Γ.g.nH then 1 else 0
    | _, _ => 0
  let is : List (Fin Γ.g.nH × Bool) :=
    (rest.reverse.flatMap fun ho => [(ho, false), (ho, true)]) ++ [(h0, false)]
  let f : Fin Γ.g.nH × Bool → List (FTerm (Fin 4 → ℂ)) := fun i =>
    if i.2 then vertexLineD t pm ch (Γ.g.vtx i.1) ++ ctVertexLineD t H pm i.1
    else quarkLineD t H η i.1
  let n : Fin Γ.g.nH × Bool → ℕ → ℕ := fun i a => if i.2 then vc i.1 a else 0
  have he : chainElemsD t H η pm (h0 :: rest) ch = is.map f := by
    simp [chainElemsD, is, f, List.map_flatMap]
  have hq (ho : Fin Γ.g.nH) : ∀ w ∈ quarkLineD t H η ho, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 = 0 := by
    intro w hw hn
    have hword := quarkLineD_labelFree_of_dir_zero t (H := H) rfl η ho w hw hn
    have hvec {x : Atom (Fin 4 → ℂ)} (hx : x ∈ w.2) : ∃ v, x = .vec v := by
      have hh := List.all_eq_true.mp hword x hx
      cases x with
      | vec v => exact ⟨v, rfl⟩
      | idx _ => cases hh
      | lT => cases hh
    refine ⟨List.countP_eq_zero.mpr fun x hx => ?_,
      fun a => List.countP_eq_zero.mpr fun x hx => ?_⟩
    · obtain ⟨v, rfl⟩ := hvec hx
      simp [Atom.isLT]
    · obtain ⟨v, rfl⟩ := hvec hx
      simp [Atom.hasLabel]
  have hf : ∀ i ∈ is, ∀ w ∈ f i, w.1 ≠ 0 →
      ltCount w.2 = 0 ∧ ∀ a, labelCount a w.2 = n i a := by
    rintro ⟨ho, b⟩ hi w hw hn
    cases b
    · exact hq ho w hw hn
    · have hmem : ho ∈ rest := by simpa [is] using hi
      have hv := hok ho hmem
      have hct : ctVertexLineD t H pm ho = [] := by
        rcases hv with ⟨g, hg⟩ | ⟨g, -, -, -, -, -, -, hg, -⟩ <;> simp [ctVertexLineD, hg]
      have hw' : w ∈ vertexLineD t pm ch (Γ.g.vtx ho) := by
        simpa [f, hct] using hw
      exact vertexLineD_labelCount_of_vtxG t pm ch hv w hw' hn
  have hs (a : ℕ) : ∀ l : List (Fin Γ.g.nH),
      ((l.flatMap fun ho => [(ho, false), (ho, true)]).map fun i => n i a).sum =
        (l.map fun ho => vc ho a).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih => simp [List.flatMap_cons, n, ih]
  intro w hw hn
  simp only [chainLineD, fsmul, List.mem_map] at hw
  obtain ⟨u, hu, rfl⟩ := hw
  have hu' : u ∈ (is.map f).foldr fmul fone := by
    rw [← he]
    exact hu
  obtain ⟨h1, h2⟩ := foldr_fmul_labelCount is f n hf u hu' (fun h => hn (by simp [h]))
  refine ⟨h1, fun a => (h2 a).trans ?_⟩
  change _ = (rest.map fun ho => vc ho a).sum
  simp only [is, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hs]
  simp [n, List.sum_reverse]

/-- **[GE.15.g8] The choice of gluon terms after the contraction** [GE.E24g2], for the term `x` of
the inner gluon line of representative `r`. -/
noncomputable def gggChoice (t : Term Γ) (L : FullLoop Γ) (μT : Fin Γ.g.nH → Fin 4)
    (r : Fin Γ.g.nH) (x : ℂ × GEnd × GEnd) : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) :=
  let ch := (r, x) :: (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)
  ch.map (gggEntryD t ⟨0, L, 0, true⟩ ch)

/-- **[GE.15.g8] One gluon term:** the vertices of the chain have the shapes [GE.15.g8] and the
value of the chain line at `l = 0` is the chain [GE.15.g6] with the gluon slot contracted with the
three-gluon vertex and the tensor of the term. -/
theorem GggShape.term (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (L : FullLoop Γ)
    (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (pm : PhotonMode) {x : ℂ × GEnd × GEnd} (hx : GoodTerm x)
    {r : Fin Γ.g.nH} (hr : r = gV ∨ r = Γ.g.pair gV) :
    (∀ ho ∈ walkQuark Γ.g.nH h0, VtxG (gggChoice t L μT r x) (Γ.g.vtx ho)) ∧
    ∀ y, fval0 y (chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: walkQuark Γ.g.nH h0)
        (gggChoice t L μT r x)) =
      ∑ ν : Fin 4, (∑ μ : Fin 4, gggX t L μT vG gV (Chain.basisSlot μ) *
        (if r = gV then endTensor x μ ν else endTensor x ν μ)) •
        gChain t L η μT h0 gV (Chain.basisSlot ν) (photonVec t pm y) (photonVec t pm y) := by
  classical
  obtain ⟨c, ts, hts, hentry, hvec⟩ := S.gggEntryD_inner t L μT hx hr
  have hne := S.noext gV
  have hch : gggChoice t L μT r x =
      (r, (c, if r = gV then GEnd.lin [] else .lin ts, if r = gV then .lin ts else .lin [])) ::
        (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT) := by
    unfold gggChoice
    dsimp only
    rw [List.map_cons, hentry, List.map_map]
    congr 1
    exact List.map_congr_left fun h hh => gggEntryD_tgt t _ _ μT hh
  have hC : (gggChoice t L μT r x).find?
      (fun e => e.1 == Γ.g.pair gV || Γ.g.pair e.1 == Γ.g.pair gV) =
      some (r, (c, if r = gV then GEnd.lin [] else .lin ts,
        if r = gV then .lin ts else .lin [])) := by
    rw [hch, List.find?_cons_of_pos]
    rcases hr with rfl | rfl <;> simp
  have hCe : (if (r == Γ.g.pair gV) = true then
      (if r = gV then GEnd.lin [] else .lin ts) else
        (if r = gV then GEnd.lin ts else .lin [])) = .lin ts := by
    rcases hr with rfl | rfl
    · simp [Ne.symm hne]
    · simp [hne]
  have hT (g) (hg : g ∈ tl) : ∃ r', (gggChoice t L μT r x).find?
      (fun e => e.1 == g || Γ.g.pair e.1 == g) =
        some (r', (1, GEnd.lin [(1, [Chain.Atom.vec (Chain.basisSlot (μT (Γ.g.pair g)))])],
          GEnd.lin [(1, [Chain.Atom.vec (Chain.basisSlot (μT (Γ.g.pair g)))])])) := by
    obtain ⟨hgf, hgt, hgn⟩ := S.tlp _ hg
    obtain ⟨r', hr'⟩ := find_tgtGluonEntry_of_dual S.dual S.noext μT hgf hgt hgn
    have hd := List.nodup_append.1 S.freeNodup
    have hn1 : gV ≠ g := fun h => hd.2.2 _ hg _ (List.mem_cons_self) h.symm
    have hn2 : Γ.g.pair gV ≠ g := fun h =>
      hd.2.2 _ hg _ (List.mem_cons_of_mem _ List.mem_cons_self) h.symm
    refine ⟨r', ?_⟩
    rw [hch, List.find?_cons_of_neg, hr']
    rcases hr with rfl | rfl <;> simp [hn1, hn2, Γ.g.pair_invol]
  have hvG : ∀ ho ∈ walkQuark Γ.g.nH h0, VtxG (gggChoice t L μT r x) (Γ.g.vtx ho) := by
    intro ho hho
    rcases S.kinds hho with h | ⟨⟨f, hf⟩, k, hk, rfl | hkt⟩
    · exact Or.inl h
    · exact Or.inr ⟨f, _, r, c, _, _, ts, hf, hk, hC, hCe, hts⟩
    · obtain ⟨r', hr'⟩ := hT k hkt
      refine Or.inr ⟨f, k, r', 1, _, _, _, hf, hk, hr', ite_self _, fun w hw => ?_⟩
      rw [List.mem_singleton] at hw
      subst hw
      exact Or.inl ⟨_, rfl⟩
  refine ⟨hvG, fun y => ?_⟩
  have hqq {f : Fin nf} {v : Fin Γ.g.nV} {k r' : Fin Γ.g.nH} {c' : ℂ} {e1 e2 : GEnd}
      {ts' : List (Chain.FTerm (Fin 4 → ℂ))} (hf : Γ.g.kind v = .qqg f)
      (hk : findField Γ v .gluon 0 = some k)
      (hfi : (gggChoice t L μT r x).find? (fun e => e.1 == k || Γ.g.pair e.1 == k) =
        some (r', (c', e1, e2)))
      (hen : (if (r' == k) = true then e1 else e2) = .lin ts') (hg : GoodEnd ts') :
      fval0 y (vertexLineD t pm (gggChoice t L μT r x) v) =
        Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) •
          DiracModel4.γ (ftVecD ts') := by
    unfold vertexLineD
    simp only [hf, hk, hfi, hen]
    rw [fval0_fsmul, fval0_goodEnd y hg]
    simp [Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11]
  have hvv : ∀ ho ∈ walkQuark Γ.g.nH h0,
      fval0 y (vertexLineD t pm (gggChoice t L μT r x) (Γ.g.vtx ho)) +
        fval0 y (ctVertexLineD t ⟨0, L, 0, true⟩ pm ho) =
      slotMat t μT gV (ftVecD ts) (photonVec t pm y) (photonVec t pm y) (Γ.g.vtx ho) := by
    intro ho hho
    rcases S.kinds hho with ⟨f, hf⟩ | ⟨⟨f, hf⟩, k, hk, hkk⟩
    · rw [ctVertexLineD_eq_nil t _ pm ho (by simp [hf]) (by simp [hf]), fval0_nil, add_zero,
        fval0_vertexLineD_current y t pm _ hf]
      simp only [slotMat, hf, ite_self]
      cases pm <;> rfl
    · rw [ctVertexLineD_eq_nil t _ pm ho (by simp [hf]) (by simp [hf]), fval0_nil, add_zero]
      by_cases hkg : k = Γ.g.pair gV
      · subst hkg
        rw [hqq hf hk hC hCe hts]
        simp only [slotMat, hf, hk, ite_true]
      · obtain ⟨r', hr'⟩ := hT k (hkk.resolve_left hkg)
        rw [hqq hf hk hr' (ite_self _) (by
          intro w hw
          rw [List.mem_singleton] at hw
          subst hw
          exact Or.inl ⟨_, rfl⟩)]
        simp [slotMat, hf, hk, hkg, ftVecD]
  have hcoef : ((gggChoice t L μT r x).map fun e => e.2.1).prod = c := by
    rw [hch, List.map_cons, List.prod_cons, prod_tgtGluonEntry_coeff, mul_one]
  rw [fval0_chainLineD, hcoef, fval0_chainElemsD y t (H := ⟨0, L, 0, true⟩) rfl]
  have hprod : ((walkQuark Γ.g.nH h0).reverse.map fun ho => quarkLineMat t L η ho *
      (fval0 y (vertexLineD t pm (gggChoice t L μT r x) (Γ.g.vtx ho)) +
        fval0 y (ctVertexLineD t ⟨0, L, 0, true⟩ pm ho))) =
      (walkQuark Γ.g.nH h0).reverse.map fun ho => quarkLineMat t L η ho *
        slotMat t μT gV (ftVecD ts) (photonVec t pm y) (photonVec t pm y) (Γ.g.vtx ho) :=
    List.map_congr_left fun ho hho => by rw [hvv ho (List.mem_reverse.1 hho)]
  have hlin := S.isLinV_w t L η μT (photonVec t pm y) (photonVec t pm y) (ftVecD ts)
  simp only at hlin
  calc _ = c • gChain t L η μT h0 gV (ftVecD ts) (photonVec t pm y) (photonVec t pm y) := by
        unfold gChain
        rw [← hprod]
    _ = _ := by
        rw [hlin, Finset.smul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [smul_smul, hvec ν]
        rfl

/-- **[GE.15.g8]** The two photon vertices of the chain. -/
theorem GggShape.sum_photon (S : GggShape Γ h0 vT vG gV e tl hL hR) (a : ℕ) :
    ((walkQuark Γ.g.nH h0).map fun ho => match PhotonMode.metric, Γ.g.kind (Γ.g.vtx ho) with
      | .metric, .current _ => if a = Γ.g.nH then 1 else 0
      | _, _ => 0).sum = if a = Γ.g.nH then 2 else 0 := by
  classical
  have hLR : hL ≠ hR := by
    rintro h
    have h1 := S.hLs
    rw [h, S.hRs] at h1
    cases h1
  have hpt : ∀ ho ∈ walkQuark Γ.g.nH h0,
      (match PhotonMode.metric, Γ.g.kind (Γ.g.vtx ho) with
        | .metric, .current _ => if a = Γ.g.nH then 1 else 0
        | _, _ => 0) = (if ho = hL then (if a = Γ.g.nH then 1 else 0) else 0) +
          (if ho = hR then (if a = Γ.g.nH then 1 else 0) else 0) := by
    intro ho hho
    obtain ⟨fL, hfL⟩ := S.hLc
    obtain ⟨fR, hfR⟩ := S.hRc
    by_cases h1 : ho = hL
    · subst h1; simp [hfL, hLR]
    by_cases h2 : ho = hR
    · subst h2; simp [hfR, h1]
    · rcases S.kinds hho with h | ⟨⟨f, hf⟩, -⟩
      · exact ((S.hcur ho hho h).elim h1 h2).elim
      · simp [hf, h1, h2]
  rw [List.map_congr_left hpt, ← List.sum_toFinset _ S.nodup, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [List.mem_toFinset, S.hLm, S.hRm, ite_true]
  split_ifs <;> rfl

/-- **[GE.15.g8]** Value at `l = 0` of a concatenation of flat lines. -/
theorem fval0_flatMap {β : Type*} (y : ℕ → Fin 4 → ℂ) (l : List β)
    (f : β → List (Chain.FTerm (Fin 4 → ℂ))) :
    fval0 y (l.flatMap f) = (l.map fun b => fval0 y (f b)).sum := by
  induction l with
  | nil => simp [fval0_nil]
  | cons b l ih => rw [List.flatMap_cons, fval0_append, ih, List.map_cons, List.sum_cons]

/-- **[GE.15.g8]** The cut test reads the line, not the orientation. -/
theorem isCut_pair (h : Fin Γ.g.nH) : Canon.isCut Γ (Γ.g.pair h) = Canon.isCut Γ h := by
  simp only [Canon.isCut, Γ.g.pair_invol]
  rw [Bool.and_comm (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) != .target)]
  congr 1
  exact bne_comm

/-- **[GE.15.g8] Gauge condition on the inner gluon line:** Feynman gauge, or a cut line, or a
K-gluon or transverse mark. The covariant line at `ξ ≠ 1` is excluded (B89). -/
def InnerGauge (t : Term Γ) (gV : Fin Γ.g.nH) : Prop :=
  t.kin.gaugeParam = 1 ∨ Canon.isCut Γ gV = true ∨ t.gnum gV ≠ .feynman ∨
    t.gnum (Γ.g.pair gV) ≠ .feynman

/-- **[GE.15.g8] Flat side of the Dirac identity:** the `d = 4` chain matrix [GE.E24g3] at the tree
split is the contracted chain [GE.15.g6] with the photon indices of the mode. -/
theorem GggShape.chainMatGD_four (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ)
    (L : FullLoop Γ) (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (hξ : InnerGauge t gV) :
    chainMatGD t ⟨0, L, 0, true⟩ η 4 .metric (h0 :: walkQuark Γ.g.nH h0) μT =
        ∑ ρ : Fin 4, DiracModel4.η ρ • gTot t L η μT h0 vG gV (Pi.single ρ 1) (Pi.single ρ 1) ∧
      chainMatGD t ⟨0, L, 0, true⟩ η 4 .momenta (h0 :: walkQuark Γ.g.nH h0) μT =
        gTot t L η μT h0 vG gV (cvec t.kin.projectorP) (cvec t.kin.projectorP) := by
  classical
  set r := min gV (Γ.g.pair gV) with hrdef
  have hr : r = gV ∨ r = Γ.g.pair gV := min_choice _ _
  have hgood := goodTerm_gluonTermsD t L η r
  have hflat (pm : PhotonMode) :
      chainMatGD t ⟨0, L, 0, true⟩ η 4 pm (h0 :: walkQuark Γ.g.nH h0) μT =
        flatMatD ⟨0, L, 0, true⟩ 4 ((gluonTermsD t ⟨0, L, 0, true⟩ η r).flatMap fun x =>
          chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: walkQuark Γ.g.nH h0) (gggChoice t L μT r x)) := by
    have hsec {β : Type _} (l : List β) : [l].sections = l.map fun b => [b] := by
      simp [List.sections, List.map_eq_flatMap]
    unfold chainMatGD
    rw [S.inner, List.map_cons, List.map_nil, hsec, List.map_map, List.flatMap_map]
    rfl
  have hval (pm : PhotonMode) (y : ℕ → Fin 4 → ℂ) :
      fval0 y ((gluonTermsD t ⟨0, L, 0, true⟩ η r).flatMap fun x =>
          chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: walkQuark Γ.g.nH h0) (gggChoice t L μT r x)) =
        gTot t L η μT h0 vG gV (photonVec t pm y) (photonVec t pm y) := by
    rw [fval0_flatMap, List.map_congr_left fun x hx =>
      (S.term t L η μT pm (hgood x hx) hr).2 y]
    have hswap (l : List (ℂ × GEnd × GEnd)) (T : ℂ × GEnd × GEnd → Fin 4 → Fin 4 → ℂ)
        (X : Fin 4 → ℂ) (G : Fin 4 → Matrix (Fin 4) (Fin 4) ℂ) :
        (l.map fun x => ∑ ν : Fin 4, (∑ μ : Fin 4, X μ * T x μ ν) • G ν).sum =
          ∑ ν : Fin 4, (∑ μ : Fin 4, X μ * (l.map fun x => T x μ ν).sum) • G ν := by
      induction l with
      | nil => simp
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons, ih, mul_add, Finset.sum_add_distrib, add_smul]
    refine (hswap _ (fun x μ ν => if r = gV then endTensor x μ ν else endTensor x ν μ)
      (fun μ => gggX t L μT vG gV (Chain.basisSlot μ)) (fun ν => gChain t L η μT h0 gV
        (Chain.basisSlot ν) (photonVec t pm y) (photonVec t pm y))).trans ?_
    unfold gTot
    refine Finset.sum_congr rfl fun ν _ => congrArg₂ (· • ·)
      (Finset.sum_congr rfl fun μ _ => congrArg₂ (· * ·) rfl ?_) rfl
    obtain ⟨f, hf⟩ := S.gCk
    have hk1 : Γ.g.kind (Γ.g.vtx gV) ≠ .target := by rw [S.gVv, S.kindG]; simp
    have hk2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair gV)) ≠ .target := by simp [hf]
    unfold innerNum
    rcases lt_or_gt_of_ne (Ne.symm (S.noext gV)) with hq | hq
    · have hrg : r = gV := min_eq_left hq.le
      rw [hrg]
      simp only [ite_true, hq]
      exact sum_endTensor_gluonTermsD t L η hk1 hk2 hξ μ ν
    · have hrg : r = Γ.g.pair gV := min_eq_right hq.le
      rw [hrg]
      simp only [S.noext gV, ite_false, not_lt.2 hq.le]
      refine sum_endTensor_gluonTermsD t L η hk2 (by rwa [Γ.g.pair_invol]) ?_ ν μ
      rw [Γ.g.pair_invol, isCut_pair]
      rcases hξ with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
  have hcount (pm : PhotonMode) : ∀ w ∈ (gluonTermsD t ⟨0, L, 0, true⟩ η r).flatMap (fun x =>
      chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: walkQuark Γ.g.nH h0) (gggChoice t L μT r x)),
      w.1 ≠ 0 → Chain.ltCount w.2 = 0 ∧ ∀ a, Chain.labelCount a w.2 =
        ((walkQuark Γ.g.nH h0).map fun ho => match pm, Γ.g.kind (Γ.g.vtx ho) with
          | .metric, .current _ => if a = Γ.g.nH then 1 else 0
          | _, _ => 0).sum := by
    intro w hw hn
    obtain ⟨x, hx, hwx⟩ := List.mem_flatMap.1 hw
    exact chainLineD_labelCount_vtxG t L η pm h0 _ _
      (S.term t L η μT pm (hgood x hx) hr).1 w hwx hn
  constructor
  · rw [hflat, flatMatD_four_of_paired_no_lt _ rfl _ [Γ.g.nH] (fun _ => 0)
      (List.nodup_singleton _) (fun w hw hn => ?_)]
    · simp only [Chain.semF, hval, photonVec, Function.update_self]
    · obtain ⟨h1, h2⟩ := hcount .metric w hw hn
      have h3 : ∀ a, Chain.labelCount a w.2 = if a ∈ [Γ.g.nH] then 2 else 0 := fun a => by
        rw [h2 a, S.sum_photon a]
        simp
      refine ⟨h1, ?_, h3⟩
      have h4 := h3 Γ.g.nH
      have h5 : Chain.labelCount Γ.g.nH w.2 ≤ w.2.length := List.countP_le_length
      simp only [List.mem_singleton, ite_true] at h4
      simp only [List.length_singleton]
      omega
  · rw [hflat, flatMatD_four_of_paired_no_lt _ rfl _ [] (fun _ => 0) List.nodup_nil
      (fun w hw hn => ?_)]
    · simp only [Chain.semF, hval, photonVec]
    · obtain ⟨h1, h2⟩ := hcount .momenta w hw hn
      exact ⟨h1, Nat.zero_le _, fun a => by rw [h2 a]; simp⟩

/-- **[GE.15.g8] The Dirac identity** of [GE.15.g4] for one target-fed three-gluon vertex. -/
theorem GggShape.diracSumG_eq (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (σ : Assign Γ)
    (hσ : tgtSpinOnly σ) (hc : colorFactorD t σ ≠ 0) (L : FullLoop Γ) (η : ℝ)
    (hξ : InnerGauge t gV) :
    diracSumG t σ L η =
      ((-(photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) •
          chainMatGD t ⟨0, L, 0, true⟩ η 4 .metric (h0 :: walkQuark Γ.g.nH h0) (spinOf σ) +
        (photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 •
          chainMatGD t ⟨0, L, 0, true⟩ η 4 .momenta (h0 :: walkQuark Γ.g.nH h0) (spinOf σ))
        (spinOf σ (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0))) (spinOf σ h0) := by
  obtain ⟨hM, hP⟩ := S.chainMatGD_four t L η (spinOf σ) hξ
  rw [hM, hP, S.gTot_bilin t L η (spinOf σ) (cvec t.kin.projectorP) (cvec t.kin.projectorP)]
  unfold diracSumG
  simp only [S.fibreSum t σ hσ hc L η]
  have hw := sum_photonWeight_mul 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i (fun ρL ρR =>
    gTot t L η (spinOf σ) h0 vG gV (Pi.single ρL 1) (Pi.single ρR 1)
      (spinOf σ (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0))) (spinOf σ h0))
  refine hw.trans ?_
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, neg_mul,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]

/-- **[GE.15.g8] The `d = 4` bridge for one target-fed three-gluon vertex:** [GE.E26g]
`preIntegrandGD` at `d = 4` and the tree split is the four-dimensional [GE.E13]. Scope: chains of
shape [GE.15.g6]; the inner gluon line in Feynman gauge, cut, or marked [GE.15.g8]. -/
theorem preIntegrandGD_four_eq (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ)
    (hoc : openChainG t = some (h0 :: walkQuark Γ.g.nH h0)) (L : FullLoop Γ) (η : ℝ)
    (hξ : InnerGauge t gV) :
    preIntegrandGD t ⟨0, L, 0, true⟩ η 4 = preIntegrand t L η := by
  obtain ⟨vT', hvT⟩ : ∃ v, (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) =
      some v := by
    cases h : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) with
    | some v => exact ⟨v, rfl⟩
    | none => exact absurd S.kindT (by simpa using List.find?_eq_none.1 h vT (List.mem_finRange _))
  refine preIntegrandGD_four_eq_of_dirac t hoc hvT (h0 := h0)
    (hk := (walkQuark Γ.g.nH h0).getLastD h0) rfl ?_ L η fun σ hσ hc =>
      S.diracSumG_eq t.factorTerm σ hσ hc L η hξ
  rw [List.getLast?_cons, List.getLastD_eq_getLast?]

end GE

end DISFact
