import DISFact.Assembly.UVVertexBarTarget
import DISFact.Assembly.RouteGluonChord

/-!
# [R.15a.3.p2] The mirror routing of the Right vertex graphs (B62 V9.5, second lemma, routing part)

`χ` maps a half-edge of `vertexLeft` to the half-edge of `vertexRight` with the same field and momentum; the loop momenta
change sign. Both flows.
-/

namespace DISFact.CtGraphs

open Chain DISFact.GE MeasureTheory Filter
open scoped Topology ComplexConjugate

/-- **[R.15a.3.p2.v168] `A₀` of a conjugate input**, if the two limits exist. -/
theorem uvLogCoeff_conj {F : ℝ → ℂ} {L A : ℂ} (h : Tendsto F atTop (𝓝 L))
    (h' : Tendsto (fun t : ℝ => (t : ℂ) * (F t - L)) atTop (𝓝 A)) :
    uvLogCoeff (fun t => conj (F t)) = conj (uvLogCoeff F) := by
  have hc := (Complex.continuous_conj.tendsto L).comp h
  have hc' := (Complex.continuous_conj.tendsto A).comp h'
  have e : uvLead F = L := h.limUnder_eq
  have e' : uvLead (fun t => conj (F t)) = conj L := hc.limUnder_eq
  rw [uvLogCoeff, uvLogCoeff, e, e', h'.limUnder_eq]
  refine Tendsto.limUnder_eq (hc'.congr fun t => ?_)
  simp only [Function.comp_apply, map_mul, map_sub, Complex.conj_ofReal]

/-- **[R.15a.3.p2.v169]** The line map `χ` from `vertexLeftQ a f` to `vertexRightQ a f` (B62 V9.5). -/
def rightChi : Fin 12 → Fin 12 := ![2, 6, 10, 1, 9, 7, 3, 5, 11, 4, 0, 8]

/-- **[R.15a.3.p2.v169]** Its inverse. -/
def rightChiInv : Fin 12 → Fin 12 := ![10, 3, 0, 6, 9, 7, 1, 5, 11, 4, 2, 8]

/-- **[R.15a.3.p2.v169]** The vertex map: `1 ↔ 2`. -/
def rightNu : Fin 5 → Fin 5 := ![0, 2, 1, 3, 4]

/-- **[R.15a.3.p2.v169]** The incidence data of the two graphs, as plain functions. -/
def chiVtx : Fin 12 → Fin 5 := ![0, 0, 3, 3, 3, 1, 1, 4, 4, 4, 2, 2]

/-- **[R.15a.3.p2.v169]** The pairing of `vertexLeftQ a f`. -/
def chiPairL : Fin 12 → Fin 12 := ![3, 10, 6, 0, 9, 8, 2, 11, 5, 4, 1, 7]

/-- **[R.15a.3.p2.v169]** The pairing of `vertexRightQ a f`. -/
def chiPairR : Fin 12 → Fin 12 := ![6, 2, 1, 10, 9, 8, 0, 11, 5, 4, 3, 7]

/-- **[R.15a.3.p2.v169a]** Incidence: `χ` commutes with the pairing, and the far end of `χ h` is at the image of the
vertex of `h`. -/
theorem rightChi_facts :
    (∀ h, chiPairR (rightChi h) = rightChi (chiPairL h)) ∧
      (∀ h, chiVtx (chiPairR (rightChi h)) = rightNu (chiVtx h)) ∧
      (∀ h, chiVtx (rightChiInv (chiPairR h)) = rightNu (chiVtx h)) ∧
      (∀ h, rightChi (rightChiInv h) = h) ∧ (∀ h, rightChiInv (rightChi h) = h) ∧ (∀ v, rightNu (rightNu v) = v) ∧
      ∀ h, chiPairR (chiPairR h) = h := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-- **[R.15a.3.p2.v169b]** Conservation transported along `χ`. -/
theorem sum_rightChi {M : Type*} [AddCommGroup M] (F : Fin 12 → M) (hF : ∀ h, F (chiPairR h) = -F h) (v : Fin 5) :
    ∑ h ∈ Finset.univ.filter (fun h => chiVtx h = v), F (rightChi h) =
      -∑ h ∈ Finset.univ.filter (fun h => chiVtx h = rightNu v), F h := by
  obtain ⟨-, h3, h4, h5, h6, h7, hp⟩ := rightChi_facts
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' (fun h => chiPairR (rightChi h)) (fun h => rightChiInv (chiPairR h)) ?_ ?_ ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h3 h).trans (congrArg _ (Finset.mem_filter.mp hh).2)⟩
  · intro h hh
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (h4 h).trans ((congrArg _ (Finset.mem_filter.mp hh).2).trans (h7 v))⟩
  · intro h _
    beta_reduce
    rw [hp, h6]
  · intro h _
    beta_reduce
    rw [h5, hp]
  · intro h _
    rw [hF, neg_neg]

/-- **[R.15a.3.p2.v169b]** The sources of `q` have opposite signs: the sides are flipped. -/
theorem qSource_rightNu {nf : ℕ} (a : Bool) (f : Fin nf) (v : Fin 5) :
    qSource (vertexRightQ a f) (rightNu v) = -qSource (vertexLeftQ a f) v := by
  fin_cases v <;> simp [qSource, VertexKind.photonFlavor, rightNu]

/-- **[R.15a.3.p2.v169b]** The conditions on the mirrored coefficients, on plain functions. -/
theorem rightMirror_data {n : ℕ} (L : Fin 12 → Fin n → ℤ) (hL : ∀ h, L (chiPairR h) = -L h)
    (cL : ∀ v, ∑ h ∈ Finset.univ.filter (fun h => chiVtx h = v), L h = 0) (c : Fin n → Fin 12)
    (hc : ∀ j, L (c j) = Pi.single j 1) :
    (∀ h, -L (rightChi (chiPairL h)) = - -L (rightChi h)) ∧
      (∀ v, ∑ h ∈ Finset.univ.filter (fun h => chiVtx h = v), -L (rightChi h) = 0) ∧
      ∀ j, -L (rightChi (rightChiInv (chiPairR (c j)))) = Pi.single j 1 := by
  obtain ⟨h1, -, -, h5, -, -, -⟩ := rightChi_facts
  refine ⟨fun h => ?_, fun v => ?_, fun j => ?_⟩
  · rw [← h1, hL]
  · rw [Finset.sum_neg_distrib, sum_rightChi L hL, cL, neg_zero, neg_zero]
  · rw [h5, hL, neg_neg, hc]

/-- **[R.15a.3.p2.v169c] The mirror routing** on `vertexLeftQ a f`: `loopCoeff' h = −loopCoeff (χ h)`,
`qCoeff' h = qCoeff (χ h)`. -/
def rightMirrorRoute {nf : ℕ} (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexRightQ a f)) :
    MomentumRouting (vertexLeftQ a f) :=
  let L : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ := R.loopCoeff
  let q : Fin 12 → ℤ := R.qCoeff
  let c : Fin (12 / 2 + 1 - 5) → Fin 12 := R.coord
  have d := rightMirror_data L R.pair_loop R.cons_loop c R.coord_loop
  { loopCoeff := fun h => -L (rightChi h)
    qCoeff := fun h => q (rightChi h)
    pair_loop := d.1
    pair_q := fun h => (congrArg q (rightChi_facts.1 h).symm).trans (R.pair_q (rightChi h))
    cons_loop := d.2.1
    cons_q := fun v => (sum_rightChi q R.pair_q v).trans
      ((congrArg Neg.neg ((R.cons_q (rightNu v)).trans (qSource_rightNu a f v))).trans (neg_neg _))
    coord := fun j => rightChiInv (chiPairR (c j))
    coord_loop := d.2.2 }

/-- **[R.15a.3.p2.v169d]** The centre conditions on plain functions. -/
theorem centre_rightMirror_data {n : ℕ} (L : Fin 12 → Fin n → ℤ) (o u : Fin n) (p : ∀ j, L 10 j = -L 3 j)
    (h1 : L 5 o = 1 ∨ L 5 o = -1) (h2 : L 5 u = 0) (h3 : L 3 u = 1 ∨ L 3 u = -1) (h4 : L 3 o = -1 * L 5 o) :
    (-L 5 o = 1 ∨ -L 5 o = -1) ∧ -L 5 u = 0 ∧ (-L 10 u = 1 ∨ -L 10 u = -1) ∧ -L 10 o = 1 * -L 5 o := by
  rw [p, p]
  omega

/-- **[R.15a.3.p2.v169c]** The mirrored coefficients at a half-edge. -/
theorem rightMirrorRoute_loopCoeff {nf : ℕ} (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexRightQ a f)) (h : Fin 12) :
    (rightMirrorRoute a f R).loopCoeff h =
      (let L : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ := R.loopCoeff; -L (rightChi h)) := rfl

/-- **[R.15a.3.p2.v169c]** The mirrored coefficients at a half-edge with known image. -/
theorem rightMirrorRoute_apply {nf : ℕ} (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexRightQ a f))
    (h h' : Fin 12) (e : rightChi h = h') (j : Fin (12 / 2 + 1 - 5)) :
    let L : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ := R.loopCoeff
    let M : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ := (rightMirrorRoute a f R).loopCoeff
    M h j = -(L h' j) := by
  intro L M
  have := (congrFun (rightMirrorRoute_loopCoeff a f R h) j).trans (Pi.neg_apply (L (rightChi h)) j)
  rw [e] at this
  exact this

/-- **[R.15a.3.p2.v169d]** A Left centre from its conditions on a plain function. -/
theorem centre_left_of_data {nf : ℕ} (a : Bool) (f : Fin nf) (M : MomentumRouting (vertexLeftQ a f))
    (o u : Fin (12 / 2 + 1 - 5)) (hn : o ≠ u) (ha : ∀ j, j = o ∨ j = u) (L : Fin 12 → Fin (12 / 2 + 1 - 5) → ℤ)
    (hL : L = M.loopCoeff) (h1 : L 7 o = 1 ∨ L 7 o = -1) (h2 : L 7 u = 0) (h3 : L 2 u = 1 ∨ L 2 u = -1)
    (h4 : L 2 o = 1 * L 7 o) : Centre (vertexLeftQFrame a f) M 1 o u := by
  subst hL
  exact ⟨hn, ha, h1, h2, h3, h4⟩

/-- **[R.15a.3.p2.v169d]** The mirror routing has the shell centre `κ = 1` of the Left graph. -/
theorem centre_rightMirror {nf : ℕ} (a : Bool) (f : Fin nf) {R : MomentumRouting (vertexRightQ a f)}
    {o u : Fin (12 / 2 + 1 - 5)} (h : Centre (vertexRightQFrame a f) R (-1) o u) :
    Centre (vertexLeftQFrame a f) (rightMirrorRoute a f R) 1 o u := by
  have r := centre_rightMirror_data (n := 12 / 2 + 1 - 5) R.loopCoeff o u
    (congrFun (R.pair_loop (3 : Fin 12))) h.co h.cu h.tu h.tout
  have c := rightMirrorRoute_apply a f R 7 5 (by decide)
  have t := rightMirrorRoute_apply a f R 2 10 (by decide)
  refine centre_left_of_data a f _ o u h.ne h.all _ rfl ?_ ?_ ?_ ?_
  · rw [c]; exact r.1
  · rw [c]; exact r.2.1
  · rw [t]; exact r.2.2.1
  · rw [t, c]; exact r.2.2.2

/-- **[R.15a.3.p2.v169e]** `q` avoids `{0, 3}` on the mirror: plain functions. -/
theorem mirror_q_zero (q : Fin 12 → ℤ) (hq : ∀ h, q (chiPairR h) = -q h)
    (h0 : ∀ g, chiVtx g ∈ ({0, 3} : Finset (Fin 5)) → q g = 0) (g : Fin 12)
    (hg : chiVtx g ∈ ({0, 3} : Finset (Fin 5))) : q (rightChi g) = 0 := by
  have hN : ∀ v : Fin 5, v ∈ ({0, 3} : Finset (Fin 5)) → rightNu v ∈ ({0, 3} : Finset (Fin 5)) := by decide
  have h := h0 (chiPairR (rightChi g)) (by rw [rightChi_facts.2.1 g]; exact hN _ hg)
  rw [hq] at h
  exact neg_eq_zero.mp h

/-- **[R.15a.3.p2.v169e]** The facts on `q` of a Left routing that avoids `{0, 3}`, both flows. -/
theorem vertexLeftQ_qCoeff_of_avoids {nf : ℕ} (a : Bool) (f : Fin nf) (M : MomentumRouting (vertexLeftQ a f))
    (h : ∀ g : Fin 12, chiVtx g ∈ ({0, 3} : Finset (Fin 5)) → M.qCoeff g = 0) :
    M.qCoeff 2 = 0 ∧ M.qCoeff 4 = 0 ∧ M.qCoeff 5 = M.qCoeff 7 ∧ M.qCoeff 7 = 1 :=
  vertexLeft_qCoeff_of_avoids f (routingOfFieldMap (vertexLeft f) _ M) h

/-- **[R.15a.3.p2.v169e]** The routing of every labelling of a Right graph avoids `{0, 3}`. -/
theorem vertexRightQ_q_zero {nf : ℕ} (a : Bool) (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)} {σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)}
    {R' : MomentumRouting ((vertexRightQ a f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexRightQ a f).relabel σV σH)
      ((vertexRightQ a f).relabel σV σH).regionUnion = some R') (g : Fin (vertexRightQ a f).g.nH)
    (hg : (vertexRightQ a f).g.vtx g ∈ (vertexRightQR₁ a f).A) : R'.unrelabel.qCoeff g = 0 := by
  refine canonicalRoutingAvoiding_qAvoids _ _ R' hR (σH g) ?_
  have h1 : (vertexRightQ a f).g.vtx g ∈ (vertexRightQ a f).regionUnion :=
    CutGraph.A_subset_regionUnion (Γ := vertexRightQ a f) (vertexRightQR₁ a f) hg
  rw [relabel_vtx]
  exact (mem_regionUnion_relabel _).mpr h1

/-- **[R.15a.3.p2.v169e]** `q` on the mirror routing. -/
theorem rightMirrorRoute_q {nf : ℕ} (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexRightQ a f))
    (h : ∀ g : Fin 12, chiVtx g ∈ ({0, 3} : Finset (Fin 5)) → R.qCoeff g = 0) (g : Fin 12)
    (hg : chiVtx g ∈ ({0, 3} : Finset (Fin 5))) : (rightMirrorRoute a f R).qCoeff g = 0 :=
  mirror_q_zero R.qCoeff R.pair_q h g hg

/-- **[R.15a.3.p2.v169f]** The mirror of a Right routing with centre `κ = −1` that avoids `{0, 3}`: centre `κ = 1`, and `q`
off the target and vertex `3`. -/
theorem rightMirror_facts {nf : ℕ} (a : Bool) (f : Fin nf) (R : MomentumRouting (vertexRightQ a f))
    (h1 : ∃ o u : Fin (12 / 2 + 1 - 5), Centre (vertexRightQFrame a f) R (-1) o u)
    (h : ∀ g : Fin 12, chiVtx g ∈ ({0, 3} : Finset (Fin 5)) → R.qCoeff g = 0) :
    (∃ o u : Fin (12 / 2 + 1 - 5), Centre (vertexRightQFrame a f) R (-1) o u ∧
        Centre (vertexLeftQFrame a f) (rightMirrorRoute a f R) 1 o u) ∧
      (rightMirrorRoute a f R).qCoeff 2 = 0 ∧ (rightMirrorRoute a f R).qCoeff 4 = 0 ∧
      (rightMirrorRoute a f R).qCoeff 5 = (rightMirrorRoute a f R).qCoeff 7 ∧
      (rightMirrorRoute a f R).qCoeff 7 = 1 :=
  ⟨h1.imp fun _ h => h.imp fun _ h => ⟨h, centre_rightMirror a f h⟩,
    vertexLeftQ_qCoeff_of_avoids a f _ (rightMirrorRoute_q a f R h)⟩

/-- **[R.15a.3.p2.v169f] The routing facts on the Right graphs:** the routing of every labelling satisfies the hypotheses of
`rightMirror_facts`. -/
theorem vertexRight_routing_facts {nf : ℕ} (a : Bool) (f : Fin nf)
    {σV : Equiv.Perm (Fin (vertexRightQ a f).g.nV)} {σH : Equiv.Perm (Fin (vertexRightQ a f).g.nH)}
    {R' : MomentumRouting ((vertexRightQ a f).relabel σV σH)}
    (hR : canonicalRoutingAvoiding ((vertexRightQ a f).relabel σV σH)
      ((vertexRightQ a f).relabel σV σH).regionUnion = some R') :
    (∃ o u : Fin (12 / 2 + 1 - 5), Centre (vertexRightQFrame a f) R'.unrelabel (-1) o u) ∧
      ∀ g : Fin 12, chiVtx g ∈ ({0, 3} : Finset (Fin 5)) → R'.unrelabel.qCoeff g = 0 :=
  ⟨vertexRightQ_centre_neg_one a f hR, fun g hg => vertexRightQ_q_zero a f hR g hg⟩

end DISFact.CtGraphs
