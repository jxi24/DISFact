import DISFact.Assembly.RelabelPairClass

/-!
# [R.15a.3.p2.v69]–[R.15a.3.p2.v71] Loop change between two routings

A function on half-edges that is antisymmetric under `pair` and conserved at every vertex is fixed on
the vertex skeletons by its values on the cut line and one triangle line (`TwoLoopFrame`). Two
routings with the same shell centre then differ by a relabelling and signs of the loops only
(`LoopFlip`), and `lineMomentum` [GE.8] transports along it, with no shift by `q`.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[R.15a.3.p2.v69a]** A conserved flow without sources: antisymmetric under `pair`, zero sum at
every vertex. Loop coefficients [GE.6] and differences of `q` coefficients are of this form. -/
structure Conserved (Γ : CutGraph nf) (y : Fin Γ.g.nH → ℤ) : Prop where
  /-- antisymmetry on a line -/
  pair : ∀ h, y (Γ.g.pair h) = -y h
  /-- conservation at a vertex -/
  cons : ∀ v, ∑ h ∈ Γ.g.halfEdgesAt v, y h = 0

/-- **[R.15a.3.p2.v69b]** The loop coefficients of a routing are conserved. -/
theorem MomentumRouting.conserved (R : MomentumRouting Γ) (j : Fin Γ.g.loops) :
    Conserved Γ fun h => R.loopCoeff h j where
  pair h := congrFun (R.pair_loop h) j
  cons v := by simpa using congrFun (R.cons_loop v) j

/-- **[R.15a.3.p2.v69c]** The `q` coefficients of two routings differ by a conserved flow. -/
theorem MomentumRouting.conserved_q (R R' : MomentumRouting Γ) :
    Conserved Γ fun h => R'.qCoeff h - R.qCoeff h where
  pair h := by simp only [R.pair_q, R'.pair_q]; ring
  cons v := by rw [Finset.sum_sub_distrib, R.cons_q, R'.cons_q, sub_self]

/-- **[R.15a.3.p2.v69]** Two half-edges `c`, `t` that determine every conserved flow, with the
coefficients `α`, `β`. -/
structure TwoLoopFrame (Γ : CutGraph nf) where
  /-- the first line (the cut line of the vertex skeletons) -/
  c : Fin Γ.g.nH
  /-- the second line (a triangle line) -/
  t : Fin Γ.g.nH
  /-- coefficient of the first line -/
  α : Fin Γ.g.nH → ℤ
  /-- coefficient of the second line -/
  β : Fin Γ.g.nH → ℤ
  /-- every conserved flow is fixed by its values on the two lines -/
  eq : ∀ y, Conserved Γ y → ∀ h, y h = α h * y c + β h * y t

/-- **[R.15a.3.p2.v69d]** Two routings whose `q` coefficients agree on the two lines of a frame have
the same `q` coefficients. -/
theorem TwoLoopFrame.qCoeff_eq (F : TwoLoopFrame Γ) (R R' : MomentumRouting Γ)
    (hc : R'.qCoeff F.c = R.qCoeff F.c) (ht : R'.qCoeff F.t = R.qCoeff F.t) :
    R'.qCoeff = R.qCoeff := by
  funext h
  have := F.eq _ (R.conserved_q R') h
  simp only [hc, ht, sub_self, mul_zero, add_zero] at this
  exact sub_eq_zero.mp this

/-- **[R.15a.3.p2.v69e] Shell centre of a routing** in a frame: `o` is the outer loop, `u` the UV
loop; the cut line carries only `o`, the triangle line `t` carries `u` and `κ` times the cut line's
`o`. `κ` tells the centre: the line `t` sees `ℓ_u + κ ℓ_o` up to signs. -/
structure Centre (F : TwoLoopFrame Γ) (R : MomentumRouting Γ) (κ : ℤ) (o u : Fin Γ.g.loops) :
    Prop where
  ne : o ≠ u
  all : ∀ j, j = o ∨ j = u
  co : R.loopCoeff F.c o = 1 ∨ R.loopCoeff F.c o = -1
  cu : R.loopCoeff F.c u = 0
  tu : R.loopCoeff F.t u = 1 ∨ R.loopCoeff F.t u = -1
  tout : R.loopCoeff F.t o = κ * R.loopCoeff F.c o

/-- **[R.15a.3.p2.v69g] The centre from the coordinates:** `coord o` on a line with coefficients
`(±1, 0)` of the frame, `coord u` on a line with coefficients `(−κ b, b)`, `b = ±1`. -/
theorem centre_of_coord (F : TwoLoopFrame Γ) (R : MomentumRouting Γ) (κ : ℤ)
    {o u : Fin Γ.g.loops} (hne : o ≠ u) (hall : ∀ j, j = o ∨ j = u)
    (hao : F.α (R.coord o) = 1 ∨ F.α (R.coord o) = -1) (hbo : F.β (R.coord o) = 0)
    (hbu : F.β (R.coord u) = 1 ∨ F.β (R.coord u) = -1)
    (hau : F.α (R.coord u) = -κ * F.β (R.coord u)) : Centre F R κ o u := by
  have oo := F.eq _ (R.conserved o) (R.coord o)
  have ou := F.eq _ (R.conserved u) (R.coord o)
  have uo := F.eq _ (R.conserved o) (R.coord u)
  have uu := F.eq _ (R.conserved u) (R.coord u)
  simp only [R.coord_loop, Pi.single_eq_same, Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hne.symm,
    hbo, hau, zero_mul, add_zero] at oo ou uo uu
  have hcu : R.loopCoeff F.c u = 0 := by
    rcases hao with h | h <;> rw [h] at ou <;> omega
  rw [hcu] at uu
  refine ⟨hne, hall, ?_, hcu, ?_, ?_⟩
  · rcases hao with h | h <;> rw [h] at oo <;> omega
  · rcases hbu with h | h <;> rw [h] at uu <;> omega
  · rcases hbu with h | h <;> rw [h] at uo <;> linarith

/-- **[R.15a.3.p2.v70] Signed loop relabelling** between two routings: loop `j` of `R` is loop
`e j` of `R'` with the sign `s j`, and the `q` coefficients agree. -/
structure LoopFlip (R R' : MomentumRouting Γ) where
  /-- the loops of `R'` in terms of those of `R` -/
  e : Equiv.Perm (Fin Γ.g.loops)
  /-- the orientation -/
  s : Fin Γ.g.loops → ℤ
  sq : ∀ j, s j * s j = 1
  loop : ∀ h j, R'.loopCoeff h (e j) = s j * R.loopCoeff h j
  q : R'.qCoeff = R.qCoeff

/-- **[R.15a.3.p2.v70a]** The outer and UV loop of one centre mapped to those of another. -/
theorem Centre.exists_perm {F : TwoLoopFrame Γ} {R R' : MomentumRouting Γ} {κ κ' : ℤ}
    {o u o' u' : Fin Γ.g.loops} (h : Centre F R κ o u) (h' : Centre F R' κ' o' u') :
    ∃ e : Equiv.Perm (Fin Γ.g.loops), e o = o' ∧ e u = u' := by
  by_cases hoo : o = o'
  · subst hoo
    refine ⟨1, rfl, ?_⟩
    rcases h'.all u with hu | hu
    · exact absurd hu.symm h.ne
    · exact hu
  · refine ⟨Equiv.swap o o', Equiv.swap_apply_left _ _, ?_⟩
    have h1 : o' = u := (h.all o').resolve_left (Ne.symm hoo)
    have h2 : o = u' := (h'.all o).resolve_left hoo
    rw [← h1, Equiv.swap_apply_right, h2]

/-- **[R.15a.3.p2.v70b] Within one centre** (same `κ`) and with the same `q` coefficients on the
frame, two routings differ by a signed loop relabelling: no shift by the other loop or by `q`. -/
theorem Centre.exists_loopFlip {F : TwoLoopFrame Γ} {R R' : MomentumRouting Γ} {κ : ℤ}
    {o u o' u' : Fin Γ.g.loops} (h : Centre F R κ o u) (h' : Centre F R' κ o' u')
    (hc : R'.qCoeff F.c = R.qCoeff F.c) (ht : R'.qCoeff F.t = R.qCoeff F.t) :
    ∃ L : LoopFlip R R', L.e o = o' ∧ L.e u = u' ∧
      L.s u = R'.loopCoeff F.t u' * R.loopCoeff F.t u := by
  obtain ⟨e, heo, heu⟩ := h.exists_perm h'
  have sq1 : ∀ {a : ℤ}, a = 1 ∨ a = -1 → a * a = 1 := by rintro a (rfl | rfl) <;> norm_num
  have ho := sq1 h.co
  have hu := sq1 h.tu
  have ho' := sq1 h'.co
  have hu' := sq1 h'.tu
  refine ⟨⟨e, fun j => if j = o then R'.loopCoeff F.c o' * R.loopCoeff F.c o
    else R'.loopCoeff F.t u' * R.loopCoeff F.t u, ?_, ?_, F.qCoeff_eq R R' hc ht⟩, heo, heu,
    ite_eq_right h.ne.symm⟩
  · intro j
    split_ifs
    · linear_combination (R.loopCoeff F.c o * R.loopCoeff F.c o) * ho' + ho
    · linear_combination (R.loopCoeff F.t u * R.loopCoeff F.t u) * hu' + hu
  · intro x j
    rcases h.all j with rfl | rfl
    · rw [ite_eq_left rfl, heo, F.eq _ (R.conserved j) x, F.eq _ (R'.conserved o') x, h.tout, h'.tout]
      linear_combination -(F.α x + F.β x * κ) * R'.loopCoeff F.c o' * ho
    · rw [ite_eq_right h.ne.symm, heu, F.eq _ (R.conserved j) x, F.eq _ (R'.conserved u') x, h.cu,
        h'.cu]
      linear_combination -(F.β x) * R'.loopCoeff F.t u' * hu

/-- **[R.15a.3.p2.v70c] Between two centres** the outer loop's coefficients change by a multiple of
the UV loop's: the UV loop momentum is shifted by `±(κ' − κ) ℓ_o`, again without `q`. -/
theorem Centre.loopCoeff_shear {F : TwoLoopFrame Γ} {R R' : MomentumRouting Γ} {κ κ' : ℤ}
    {o u o' u' : Fin Γ.g.loops} (h : Centre F R κ o u) (h' : Centre F R' κ' o' u')
    (x : Fin Γ.g.nH) :
    R'.loopCoeff x u' = R'.loopCoeff F.t u' * R.loopCoeff F.t u * R.loopCoeff x u ∧
      R'.loopCoeff x o' = R'.loopCoeff F.c o' * R.loopCoeff F.c o * R.loopCoeff x o +
        (κ' - κ) * R'.loopCoeff F.c o' * R.loopCoeff F.t u * R.loopCoeff x u := by
  have sq1 : ∀ {a : ℤ}, a = 1 ∨ a = -1 → a * a = 1 := by rintro a (rfl | rfl) <;> norm_num
  have ho := sq1 h.co
  have hu := sq1 h.tu
  rw [F.eq _ (R.conserved o) x, F.eq _ (R'.conserved o') x, F.eq _ (R.conserved u) x,
    F.eq _ (R'.conserved u') x, h.tout, h'.tout, h.cu, h'.cu]
  constructor
  · linear_combination -(F.β x) * R'.loopCoeff F.t u' * hu
  · linear_combination -(F.α x + F.β x * κ) * R'.loopCoeff F.c o' * ho -
      (κ' - κ) * F.β x * R'.loopCoeff F.c o' * hu

namespace LoopFlip

variable {R R' : MomentumRouting Γ} (L : LoopFlip R R')

/-- **[R.15a.3.p2.v71a]** The loop momenta of `R` from those of `R'`: `ℓ_j = s_j ℓ'_{e j}`. -/
noncomputable def mom (ℓ : FullLoop Γ) : FullLoop Γ := fun j => lcZsmul (L.s j) (ℓ (L.e j))

/-- **[R.15a.3.p2.v71] Line momenta** [GE.8] transport along a signed loop relabelling. -/
theorem lineMomentum_eq (q : LC) (h : Fin Γ.g.nH) (ℓ : FullLoop Γ) :
    lineMomentum R' q h ℓ = lineMomentum R q h (L.mom ℓ) := by
  have e1 : zlin (R'.loopCoeff h) ℓ = zlin (R.loopCoeff h) (L.mom ℓ) := by
    simp only [zlin, mom, lcZsmul]
    congr 1
    · rw [← Equiv.sum_comp L.e]
      exact Finset.sum_congr rfl fun j _ => by rw [L.loop]; push_cast; ring
    · rw [← Equiv.sum_comp L.e]
      exact Finset.sum_congr rfl fun j _ => by rw [L.loop]; push_cast; ring
    · rw [← Equiv.sum_comp L.e]
      exact Finset.sum_congr rfl fun j _ => by rw [L.loop, smul_smul]; push_cast; ring_nf
  rw [lineMomentum, lineMomentum, e1, L.q]

/-- **[R.15a.3.p2.v71b]** A momentum substitution [GE.10] of `R` as one of `R'`. -/
def sub (σ : MomSub Γ) : MomSub Γ := fun j k =>
  let p := σ (L.e.symm j) (L.e.symm k)
  let z : ℝ := (L.s (L.e.symm j) * L.s (L.e.symm k) : ℤ)
  ⟨z * p.plus, z * p.minus, z * p.perp⟩

/-- **[R.15a.3.p2.v71c]** The signs square to `1`, over `ℝ`. -/
theorem sq_real (j : Fin Γ.g.loops) : (L.s j : ℝ) * L.s j = 1 := by exact_mod_cast L.sq j

/-- **[R.15a.3.p2.v71d]** The transported substitution [R.15a.3.p2.v71b] acts as the original one
after the loop change. -/
theorem mom_sub_apply (σ : MomSub Γ) (ℓ : FullLoop Γ) :
    L.mom ((L.sub σ).apply ℓ) = σ.apply (L.mom ℓ) := by
  funext j
  have hj := L.sq_real j
  simp only [mom, MomSub.apply, CompScale.apply, sub, lcZsmul, Equiv.symm_apply_apply]
  congr 1
  · rw [← Equiv.sum_comp L.e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply]
    push_cast
    linear_combination (L.s k * (σ j k).plus * (ℓ (L.e k)).plus) * hj
  · rw [← Equiv.sum_comp L.e, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply]
    push_cast
    linear_combination (L.s k * (σ j k).minus * (ℓ (L.e k)).minus) * hj
  · rw [← Equiv.sum_comp L.e, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Equiv.symm_apply_apply, smul_smul]
    congr 1
    push_cast
    linear_combination (L.s k * (σ j k).perp) * hj

/-- **[R.15a.3.p2.v71e]** The transported identity substitution is the identity. -/
theorem sub_id : L.sub (MomSub.id Γ) = MomSub.id Γ := by
  funext j k
  by_cases h : j = k
  · subst h
    have := L.sq_real (L.e.symm j)
    simp [sub, MomSub.id, this]
  · simp [sub, MomSub.id, h]

end LoopFlip

end GE

namespace CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p2.v69f]** The frame of `vertexLeftQ a f`: cut line `7`, triangle quark line `2`. -/
def vertexLeftQFrame (a : Bool) (f : Fin nf) : GE.TwoLoopFrame (vertexLeftQ a f) where
  c := (7 : Fin 12)
  t := (2 : Fin 12)
  α := ![1, -1, 0, -1, 1, 0, 0, 1, 0, -1, 1, -1]
  β := ![0, 0, 1, 0, -1, 1, -1, 0, -1, 1, 0, 0]
  eq := by
    intro y hy
    have e0 := hy.cons 0
    have e1 := hy.cons 1
    have e2 := hy.cons 2
    have e3 := hy.cons 3
    have e4 := hy.cons 4
    have p0 := hy.pair 0
    have p1 := hy.pair 1
    have p2 := hy.pair 2
    have p4 := hy.pair 4
    have p5 := hy.pair 5
    have p7 := hy.pair 7
    simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
      at e0 e1 e2 e3 e4
    simp at p0 p1 p2 p4 p5 p7
    intro h
    fin_cases h <;> simp <;> omega

/-- **[R.15a.3.p2.v69f]** The frame of `vertexRightQ a f`: cut line `5`, triangle quark line `3`. -/
def vertexRightQFrame (a : Bool) (f : Fin nf) : GE.TwoLoopFrame (vertexRightQ a f) where
  c := (5 : Fin 12)
  t := (3 : Fin 12)
  α := ![1, -1, 1, 0, -1, 1, -1, 0, -1, 1, 0, 0]
  β := ![0, 0, 0, 1, -1, 0, 0, -1, 0, 1, -1, 1]
  eq := by
    intro y hy
    have e0 := hy.cons 0
    have e1 := hy.cons 1
    have e2 := hy.cons 2
    have e3 := hy.cons 3
    have e4 := hy.cons 4
    have p0 := hy.pair 0
    have p1 := hy.pair 1
    have p3 := hy.pair 3
    have p4 := hy.pair 4
    have p5 := hy.pair 5
    have p7 := hy.pair 7
    simp (config := {decide := true}) [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ]
      at e0 e1 e2 e3 e4
    simp at p0 p1 p3 p4 p5 p7
    intro h
    fin_cases h <;> simp <;> omega

/-- **[R.15a.3.p2.v69h] The two shell centres of `vertexLeftQ a f`:** with the outer loop on a target
line (0, 1, 3, 10), the UV loop on a triangle quark line (2, 5, 6, 8) has centre `κ = 0`. -/
theorem vertexLeftQ_centre_quark (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexLeftQ a f)) {o u : Fin (vertexLeftQ a f).g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ho : R.coord o ∈ ([0, 1, 3, 10] : List (Fin 12)))
    (hu : R.coord u ∈ ([2, 5, 6, 8] : List (Fin 12))) :
    GE.Centre (vertexLeftQFrame a f) R 0 o u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho hu
  refine GE.centre_of_coord _ R 0 hne hall ?_ ?_ ?_ ?_
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl

/-- **[R.15a.3.p2.v69h]** `vertexLeftQ a f` with the UV loop on the gluon line (4, 9): `κ = 1`. -/
theorem vertexLeftQ_centre_gluon (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexLeftQ a f)) {o u : Fin (vertexLeftQ a f).g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ho : R.coord o ∈ ([0, 1, 3, 10] : List (Fin 12)))
    (hu : R.coord u ∈ ([4, 9] : List (Fin 12))) :
    GE.Centre (vertexLeftQFrame a f) R 1 o u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho hu
  refine GE.centre_of_coord _ R 1 hne hall ?_ ?_ ?_ ?_
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl

/-- **[R.15a.3.p2.v69h]** `vertexRightQ a f` with the outer loop on a target line (0, 1, 2, 6) and
the UV loop on a triangle quark line (3, 7, 10, 11): `κ = 0`. -/
theorem vertexRightQ_centre_quark (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexRightQ a f)) {o u : Fin (vertexRightQ a f).g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ho : R.coord o ∈ ([0, 1, 2, 6] : List (Fin 12)))
    (hu : R.coord u ∈ ([3, 7, 10, 11] : List (Fin 12))) :
    GE.Centre (vertexRightQFrame a f) R 0 o u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho hu
  refine GE.centre_of_coord _ R 0 hne hall ?_ ?_ ?_ ?_
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl

/-- **[R.15a.3.p2.v69h]** `vertexRightQ a f` with the UV loop on the gluon line (4, 9): `κ = −1`. -/
theorem vertexRightQ_centre_gluon (a : Bool) (f : Fin nf)
    (R : GE.MomentumRouting (vertexRightQ a f)) {o u : Fin (vertexRightQ a f).g.loops} (hne : o ≠ u)
    (hall : ∀ j, j = o ∨ j = u) (ho : R.coord o ∈ ([0, 1, 2, 6] : List (Fin 12)))
    (hu : R.coord u ∈ ([4, 9] : List (Fin 12))) :
    GE.Centre (vertexRightQFrame a f) R (-1) o u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho hu
  refine GE.centre_of_coord _ R (-1) hne hall ?_ ?_ ?_ ?_
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases ho with h | h | h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl
  · rcases hu with h | h <;> rw [h] <;>
      first | rfl | exact Or.inl rfl | exact Or.inr rfl

end CtGraphs

end DISFact
