import DISFact.Graphs.BridgeGggLorentz

/-!
# The Dirac identity for one target-fed three-gluon vertex (B85 (A), [GE.15.g6])

For a chain with exactly one target-fed `ggg` vertex and no other inner gluon line, the `d = 4`
chain matrix [GE.E24g3] and the four-dimensional Dirac sum [GE.15.g4] are both the quark chain with
the gluon slot of the `qqg` vertex contracted with `∑_μ X(e_μ) N(μ, ν)` (`X` the three-gluon vertex
[GE.15.g5], `N` the inner line [GE.E10b]).
-/

namespace DISFact

variable {nf : ℕ} {Γ : CutGraph nf}

namespace GE

open Finset

/-- **[GE.15.g6] Shape of a chain with one target-fed three-gluon vertex** `vG` (inner half-edge
`gV`, slots `e`), target `vT`, chain `h0 :: walkQuark nH h0`, chain ends `tl` of the target gluon
lines, and photon vertices at `hL`, `hR`. All fields are finite checks on the graph. -/
structure GggShape (Γ : CutGraph nf) (h0 : Fin Γ.g.nH) (vT vG : Fin Γ.g.nV) (gV : Fin Γ.g.nH)
    (e : Fin 3 → Fin Γ.g.nH) (tl : List (Fin Γ.g.nH)) (hL hR : Fin Γ.g.nH) : Prop where
  dual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual
  noext : ∀ h, Γ.g.pair h ≠ h
  kindT : Γ.g.kind vT = .target
  kindG : Γ.g.kind vG = .ggg
  nodupV : (vT :: vG :: (walkQuark Γ.g.nH h0).map Γ.g.vtx).Nodup
  coverV : ∀ v, v ∈ vT :: vG :: (walkQuark Γ.g.nH h0).map Γ.g.vtx
  slots : GggSlots vG gV e
  slotsT : ∀ i, e i ≠ gV → e i ∈ tl
  gVf : Γ.g.field gV = .gluon
  gVv : Γ.g.vtx gV = vG
  gCk : ∃ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair gV)) = .qqg f
  gCs : findField Γ (Γ.g.vtx (Γ.g.pair gV)) .gluon 0 = some (Γ.g.pair gV)
  tlp : ∀ g ∈ tl, Γ.g.field g = .gluon ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) = .target ∧
    Γ.g.kind (Γ.g.vtx g) ≠ .target
  startT : Γ.g.kind (Γ.g.vtx h0) = .target
  startF : ∃ f, Γ.g.field h0 = .quark f
  stop : Γ.g.kind (Γ.g.vtx (Γ.g.pair ((walkQuark Γ.g.nH h0).getLastD h0))) = .target
  step : ∀ x ∈ (h0 :: walkQuark Γ.g.nH h0).zip (walkQuark Γ.g.nH h0), ∃ f,
    Γ.g.field x.2 = .quark f ∧ findField Γ (Γ.g.vtx x.2) (.quark f) 0 = some x.2 ∧
    findField Γ (Γ.g.vtx x.2) (.antiquark f) 0 = some (Γ.g.pair x.1) ∧
    (Γ.g.kind (Γ.g.vtx x.2) = .current f ∨ Γ.g.kind (Γ.g.vtx x.2) = .qqg f ∧
      ∃ hg, findField Γ (Γ.g.vtx x.2) .gluon 0 = some hg ∧ (hg = Γ.g.pair gV ∨ hg ∈ tl))
  lineNodup : (((h0 :: walkQuark Γ.g.nH h0) ++ gV :: tl).map fun h => min h (Γ.g.pair h)).Nodup
  lineCover : ∀ h, h < Γ.g.pair h →
    h ∈ ((h0 :: walkQuark Γ.g.nH h0) ++ gV :: tl).map fun h => min h (Γ.g.pair h)
  free : freeHE (Γ := Γ) =
    (tl ++ gV :: Γ.g.pair gV :: chainJunctions h0 (walkQuark Γ.g.nH h0)).toFinset
  freeNodup : (tl ++ gV :: Γ.g.pair gV :: chainJunctions h0 (walkQuark Γ.g.nH h0)).Nodup
  inner : innerGluonReps (Γ := Γ) = [min gV (Γ.g.pair gV)]
  hLm : hL ∈ walkQuark Γ.g.nH h0
  hRm : hR ∈ walkQuark Γ.g.nH h0
  hLs : Γ.side (Γ.g.vtx hL) = true
  hRs : Γ.side (Γ.g.vtx hR) = false
  hLc : ∃ f, Γ.g.kind (Γ.g.vtx hL) = .current f
  hRc : ∃ f, Γ.g.kind (Γ.g.vtx hR) = .current f
  hcur : ∀ h ∈ walkQuark Γ.g.nH h0, (∃ f, Γ.g.kind (Γ.g.vtx h) = .current f) → h = hL ∨ h = hR

/-! ### The quark chain with a free gluon slot -/

/-- **[GE.15.g6] Vertex matrix** of the chain with the inner gluon slot vector `w` (at the partner
of `gV`), target labels `μT` at the other `qqg` vertices, and photon vectors `uL`, `uR`. -/
noncomputable def slotMat (t : Term Γ) (μT : Fin Γ.g.nH → Fin 4) (gV : Fin Γ.g.nH)
    (w uL uR : Fin 4 → ℂ) (v : Fin Γ.g.nV) : Matrix (Fin 4) (Fin 4) ℂ :=
  match Γ.g.kind v with
  | .current f => Chain.sideConj (Γ.side v) (Complex.I * 1 * (t.kin.charge f : ℂ)) •
      DiracModel4.γ (if Γ.side v then uL else uR)
  | .qqg _ => match findField Γ v .gluon 0 with
    | some hg => Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) •
        DiracModel4.γ (if hg = Γ.g.pair gV then w else Chain.basisSlot (μT (Γ.g.pair hg)))
    | none => 0
  | _ => 0

/-- **[GE.15.g6] The quark chain** with the vertices [GE.15.g6] `slotMat`. -/
noncomputable def gChain (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (μT : Fin Γ.g.nH → Fin 4)
    (h0 gV : Fin Γ.g.nH) (w uL uR : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ((walkQuark Γ.g.nH h0).reverse.map fun q =>
    quarkLineMat t L η q * slotMat t μT gV w uL uR (Γ.g.vtx q)).prod * quarkLineMat t L η h0

variable {h0 : Fin Γ.g.nH} {vT vG : Fin Γ.g.nV} {gV : Fin Γ.g.nH} {e : Fin 3 → Fin Γ.g.nH}
  {tl : List (Fin Γ.g.nH)} {hL hR : Fin Γ.g.nH}

/-- **[GE.15.g6]** A chain vertex: its predecessor on the walk. -/
theorem GggShape.exists_step (S : GggShape Γ h0 vT vG gV e tl hL hR) {q : Fin Γ.g.nH}
    (hq : q ∈ walkQuark Γ.g.nH h0) :
    ∃ p, (p, q) ∈ (h0 :: walkQuark Γ.g.nH h0).zip (walkQuark Γ.g.nH h0) := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
  refine ⟨(h0 :: walkQuark Γ.g.nH h0)[i]'(by simp; omega), ?_⟩
  exact List.mem_iff_getElem.2 ⟨i, by simp [hi], by simp⟩

/-- **[GE.15.g6]** Kinds of the chain vertices. -/
theorem GggShape.kinds (S : GggShape Γ h0 vT vG gV e tl hL hR) {q : Fin Γ.g.nH}
    (hq : q ∈ walkQuark Γ.g.nH h0) :
    (∃ f, Γ.g.kind (Γ.g.vtx q) = .current f) ∨ (∃ f, Γ.g.kind (Γ.g.vtx q) = .qqg f) ∧
      ∃ hg, findField Γ (Γ.g.vtx q) .gluon 0 = some hg ∧ (hg = Γ.g.pair gV ∨ hg ∈ tl) := by
  obtain ⟨p, hp⟩ := S.exists_step hq
  obtain ⟨f, -, -, -, h | ⟨h, hg⟩⟩ := S.step _ hp
  · exact Or.inl ⟨f, h⟩
  · exact Or.inr ⟨⟨f, h⟩, hg⟩

/-- **[GE.15.g6]** The walk visits each vertex once. -/
theorem GggShape.vtx_inj (S : GggShape Γ h0 vT vG gV e tl hL hR) {p q : Fin Γ.g.nH}
    (hp : p ∈ walkQuark Γ.g.nH h0) (hq : q ∈ walkQuark Γ.g.nH h0)
    (h : Γ.g.vtx p = Γ.g.vtx q) : p = q :=
  List.inj_on_of_nodup_map (List.nodup_cons.1 (List.nodup_cons.1 S.nodupV).2).2 hp hq h

/-- **[GE.15.g6]** The walk has no repeated half-edge. -/
theorem GggShape.nodup (S : GggShape Γ h0 vT vG gV e tl hL hR) :
    (walkQuark Γ.g.nH h0).Nodup :=
  List.Nodup.of_map _ (List.nodup_cons.1 (List.nodup_cons.1 S.nodupV).2).2

/-- **[GE.15.g6]** The chain is linear in the inner gluon slot vector. -/
theorem GggShape.isLinV_w (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (L : FullLoop Γ)
    (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (uL uR : Fin 4 → ℂ) :
    IsLinV fun w => gChain t L η μT h0 gV w uL uR := by
  obtain ⟨f, hf⟩ := S.gCk
  obtain ⟨q, hq, hqv⟩ : ∃ q ∈ walkQuark Γ.g.nH h0, Γ.g.vtx q = Γ.g.vtx (Γ.g.pair gV) := by
    have h := S.coverV (Γ.g.vtx (Γ.g.pair gV))
    simp only [List.mem_cons, List.mem_map] at h
    rcases h with h | h | h
    · rw [h, S.kindT] at hf; cases hf
    · rw [h, S.kindG] at hf; cases hf
    · exact h
  unfold gChain
  refine isLinV_mul_const _ (isLinV_prod _ (fun q w => quarkLineMat t L η q *
    slotMat t μT gV w uL uR (Γ.g.vtx q)) (List.mem_reverse.2 hq)
    (List.nodup_reverse.2 S.nodup) ?_ ?_)
  · intro b hb hne u v
    have hb' := List.mem_reverse.1 hb
    congr 1
    unfold slotMat
    rcases S.kinds hb' with ⟨g, hg⟩ | ⟨⟨g, hg⟩, k, hk, -⟩
    · simp only [hg]
    · have hkne : k ≠ Γ.g.pair gV := by
        rintro rfl
        exact hne (S.vtx_inj hb' hq ((findField_spec' _ _ _ hk).1.symm.trans hqv.symm))
      simp only [hg, hk, hkne, ite_false]
  · convert isLinV_const_mul (quarkLineMat t L η q) (isLinV_smul_γ
      (Chain.sideConj (Γ.side (Γ.g.vtx (Γ.g.pair gV))) (Complex.I * ((4 * Real.pi : ℝ) : ℂ))))
      using 1
    funext u
    simp only [slotMat, hqv, hf, S.gCs, ite_true]

/-- **[GE.15.g6]** The chain is linear in the left photon vector. -/
theorem GggShape.isLinV_uL (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (L : FullLoop Γ)
    (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (w uR : Fin 4 → ℂ) :
    IsLinV fun uL => gChain t L η μT h0 gV w uL uR := by
  obtain ⟨f, hf⟩ := S.hLc
  unfold gChain
  refine isLinV_mul_const _ (isLinV_prod _ (fun q u => quarkLineMat t L η q *
    slotMat t μT gV w u uR (Γ.g.vtx q)) (List.mem_reverse.2 S.hLm)
    (List.nodup_reverse.2 S.nodup) ?_ ?_)
  · intro b hb hne u v
    have hb' := List.mem_reverse.1 hb
    congr 1
    unfold slotMat
    rcases S.kinds hb' with ⟨g, hg⟩ | ⟨⟨g, hg⟩, k, hk, -⟩
    · have hbR := (S.hcur b hb' ⟨g, hg⟩).resolve_left hne
      simp only [hg, hbR, S.hRs, Bool.false_eq_true, ite_false]
    · simp only [hg]
  · convert isLinV_const_mul (quarkLineMat t L η hL) (isLinV_smul_γ
      (Chain.sideConj (Γ.side (Γ.g.vtx hL)) (Complex.I * 1 * (t.kin.charge f : ℂ)))) using 1
    funext u
    simp only [slotMat, hf, S.hLs, ite_true]

/-- **[GE.15.g6]** The chain is linear in the right photon vector. -/
theorem GggShape.isLinV_uR (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (L : FullLoop Γ)
    (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (w uL : Fin 4 → ℂ) :
    IsLinV fun uR => gChain t L η μT h0 gV w uL uR := by
  obtain ⟨f, hf⟩ := S.hRc
  unfold gChain
  refine isLinV_mul_const _ (isLinV_prod _ (fun q u => quarkLineMat t L η q *
    slotMat t μT gV w uL u (Γ.g.vtx q)) (List.mem_reverse.2 S.hRm)
    (List.nodup_reverse.2 S.nodup) ?_ ?_)
  · intro b hb hne u v
    have hb' := List.mem_reverse.1 hb
    congr 1
    unfold slotMat
    rcases S.kinds hb' with ⟨g, hg⟩ | ⟨⟨g, hg⟩, k, hk, -⟩
    · have hbL := (S.hcur b hb' ⟨g, hg⟩).resolve_right hne
      simp only [hg, hbL, S.hLs, ite_true]
    · simp only [hg]
  · convert isLinV_const_mul (quarkLineMat t L η hR) (isLinV_smul_γ
      (Chain.sideConj (Γ.side (Γ.g.vtx hR)) (Complex.I * 1 * (t.kin.charge f : ℂ)))) using 1
    funext u
    simp only [slotMat, hf, S.hRs, Bool.false_eq_true, ite_false]

/-! ### The common value -/

/-- **[GE.15.g6] The inner gluon line** [GE.E10b], `μ` at the `ggg` vertex and `ν` at the chain. -/
noncomputable def innerNum (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (gV : Fin Γ.g.nH)
    (μ ν : Fin 4) : ℂ :=
  if gV < Γ.g.pair gV then gluonLineNum t L η gV μ ν else gluonLineNum t L η (Γ.g.pair gV) ν μ

/-- **[GE.15.g6] The chain with the three-gluon vertex contracted**, photon vectors `uL`, `uR`. -/
noncomputable def gTot (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (μT : Fin Γ.g.nH → Fin 4)
    (h0 : Fin Γ.g.nH) (vG : Fin Γ.g.nV) (gV : Fin Γ.g.nH) (uL uR : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  ∑ ν : Fin 4, (∑ μ : Fin 4, gggX t L μT vG gV (Chain.basisSlot μ) * innerNum t L η gV μ ν) •
    gChain t L η μT h0 gV (Chain.basisSlot ν) uL uR

/-- **[GE.15.g6]** Bilinearity in the photon vectors. -/
theorem GggShape.gTot_bilin (S : GggShape Γ h0 vT vG gV e tl hL hR) (t : Term Γ) (L : FullLoop Γ)
    (η : ℝ) (μT : Fin Γ.g.nH → Fin 4) (u v : Fin 4 → ℂ) :
    gTot t L η μT h0 vG gV u v = ∑ ρL : Fin 4, ∑ ρR : Fin 4, (u ρL * v ρR) •
      gTot t L η μT h0 vG gV (Pi.single ρL 1) (Pi.single ρR 1) := by
  have h (w : Fin 4 → ℂ) : gChain t L η μT h0 gV w u v = ∑ ρL : Fin 4, ∑ ρR : Fin 4,
      (u ρL * v ρR) • gChain t L η μT h0 gV w (Pi.single ρL 1) (Pi.single ρR 1) := by
    have h1 := S.isLinV_uL t L η μT w v u
    simp only at h1
    rw [h1]
    refine Finset.sum_congr rfl fun ρL _ => ?_
    have h2 := S.isLinV_uR t L η μT w (Pi.single ρL 1) v
    simp only at h2
    rw [h2, Finset.smul_sum]
    simp only [smul_smul]
  simp only [gTot, h, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρL _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρR _ => Finset.sum_congr rfl fun ν _ => ?_
  exact smul_comm _ _ _

/-! ### Graph side -/

/-- **[GE.15.g6]** Spin sums: labels `gl` fixed by `δ`s, the two ends of the inner gluon line, and
the chain junctions. -/
theorem sum_freeSet_two {ι : Type*} [Fintype ι] [DecidableEq ι] (μ : ι → Fin 4) (cs gl : List ι)
    (x y : ι) (K : Fin 4 → Fin 4 → ℂ) (Ms : Fin 4 → List (Matrix (Fin 4) (Fin 4) ℂ))
    (a b : Fin 4) (s0 : ι → Fin 4) (hnd : (gl ++ x :: y :: cs).Nodup)
    (hl : ∀ ν, cs.length + 1 = (Ms ν).length) :
    ∑ s ∈ freeSet s0 (gl ++ x :: y :: cs).toFinset,
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod *
          (K (s x) (s y) * pathProd s (Ms (s y)) cs a b) =
      ∑ ν : Fin 4, (∑ m : Fin 4, K m ν) * (Ms ν).prod a b := by
  have hp : (gl ++ x :: y :: cs).Perm (x :: y :: (gl ++ cs)) :=
    (List.perm_middle).trans ((List.perm_middle).cons x)
  have hnd' := hp.nodup_iff.1 hnd
  rw [List.toFinset_eq_of_perm _ _ hp]
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hxy, hx⟩, hy, hgc⟩ := hnd'
  have hxl (g) (hg : g ∈ gl) : g ≠ x := fun h => hx (h ▸ List.mem_append_left _ hg)
  have hyl (g) (hg : g ∈ gl) : g ≠ y := fun h => hy (h ▸ List.mem_append_left _ hg)
  rw [sum_freeSet_erase s0 (e := x) (by simp), sum_freeSet_erase s0 (e := y)
    (by simp [Ne.symm hxy])]
  have hF : (((x :: y :: (gl ++ cs)).toFinset).erase x).erase y = (gl ++ cs).toFinset := by
    rw [List.toFinset_cons, Finset.erase_insert (by simp [hxy]; simpa using hx),
      List.toFinset_cons, Finset.erase_insert (by simpa using hy)]
  rw [hF, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← sum_freeSet_deltas_pathProd_eq_prod μ cs gl (Ms ν) a b s0 hgc (hl ν), Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hu1 : Function.update (Function.update s y ν) x m x = m := Function.update_self ..
  have hu2 : Function.update (Function.update s y ν) x m y = ν := by
    rw [Function.update_of_ne (Ne.symm hxy), Function.update_self]
  have hg : (gl.map fun g => if Function.update (Function.update s y ν) x m g = μ g then (1 : ℂ)
      else 0) = gl.map fun g => if s g = μ g then (1 : ℂ) else 0 :=
    List.map_congr_left fun g hg => by
      rw [Function.update_of_ne (hxl g hg), Function.update_of_ne (hyl g hg)]
  rw [hu1, hu2, hg, pathProd_update _ x m _ _ _ _ (fun h => hx (List.mem_append_right _ h)),
    pathProd_update _ y ν _ _ _ _ (fun h => hy (List.mem_append_right _ h))]
  ring

/-- **[GE.15.g6]** [R.15c.1.h218] from the pairing of dual species alone, with its colour `δ`. -/
theorem lineFactor_quark_of_dual_color (hd : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ) {q : Fin Γ.g.nH} {f : Fin nf}
    (hq : Γ.g.field q = .quark f) {h : Fin Γ.g.nH} (hh : h = q ∨ h = Γ.g.pair q) :
    lineFactor t σ L η h =
      quarkLineMat t L η q (spinOf σ (Γ.g.pair q)) (spinOf σ q) * lineColor σ h := by
  rcases hh with rfl | hh
  · simp only [lineFactor, lineColor, hq, spinOf, ↓reduceIte]
    first
    | (generalize hx : (if (match Γ.g.field h with | .quark _ => true | _ => false) = true then h else Γ.g.pair h) = x
       have hxq : x = h := by rw [← hx]; simp [hq]
       subst hxq
       first | (congr 1 <;> first | rfl | exact if_congr eq_comm rfl rfl) | rw [if_congr eq_comm rfl rfl])
    | (generalize hx : @ite (Fin Γ.g.nH) (_ = true) (instDecidableEqBool _ true) h (Γ.g.pair h) = x
       have hxq : x = h := by rw [← hx]; simp [hq]
       subst hxq
       first | (congr 1 <;> first | rfl | exact if_congr eq_comm rfl rfl) | rw [if_congr eq_comm rfl rfl])
  · have hq2 : q = Γ.g.pair h := by rw [hh, Γ.g.pair_invol]
    subst hq2
    have ha : Γ.g.field h = .antiquark f := by
      have := hd (Γ.g.pair h)
      rw [Γ.g.pair_invol, hq] at this
      exact this
    have hc : col3 (Γ.g.field (Γ.g.pair (Γ.g.pair h))) (σ (Γ.g.pair (Γ.g.pair h))).2 =
        col3 (Γ.g.field h) (σ h).2 :=
      congrArg (fun x => col3 (Γ.g.field x) (σ x).2) (Γ.g.pair_invol h)
    simp only [lineFactor, lineColor, ha, spinOf]
    generalize hx : (if (match Γ.g.field h with | .quark _ => true | _ => false) = true then h
      else Γ.g.pair h) = x
    have hxq : x = Γ.g.pair h := by rw [← hx]; simp [ha]
    subst hxq
    rw [hc]
    first | simp only [Bool.false_eq_true, ↓reduceIte] | rfl | simp

/-- **[GE.15.g6]** [R.15c.1.h218] from the pairing of dual species alone. -/
theorem lineFactor_quark_of_dual (hd : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ) {q : Fin Γ.g.nH} {f : Fin nf}
    (hq : Γ.g.field q = .quark f) {h : Fin Γ.g.nH} (hh : h = q ∨ h = Γ.g.pair q)
    (hc : lineColor σ h = 1) :
    lineFactor t σ L η h = quarkLineMat t L η q (spinOf σ (Γ.g.pair q)) (spinOf σ q) := by
  rw [lineFactor_quark_of_dual_color hd t σ L η hq hh, hc, mul_one]

/-- **[GE.15.g6]** A gluon line factor [GE.E10] is its numerator [GE.E10b] where the colour `δ`
holds. -/
theorem lineFactor_gluon_eq (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    {h : Fin Γ.g.nH} (hg : Γ.g.field h = .gluon) (hc : lineColor σ h = 1) :
    lineFactor t σ L η h =
      gluonLineNum t L η h (spinOf σ h) (spinOf σ (Γ.g.pair h)) := by
  have h1 : lineFactor t σ L η h =
      gluonLineNum t L η h (spinOf σ h) (spinOf σ (Γ.g.pair h)) * lineColor σ h := by
    simp only [lineFactor, lineColor, hg, spinOf]
  rw [h1, hc, mul_one]

end GE

end DISFact
