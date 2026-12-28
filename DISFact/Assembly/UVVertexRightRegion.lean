import DISFact.Assembly.UVVertexRightPre

/-!
# [R.15a.3.p2] Region terms and frame values of the Right vertex graphs under the mirror (B62 V9.5, steps r1, r4)

The mirror of a region term is the region term of the mirror (regions `{0}`, `{0, 3}`), and the one-cut values
[R.15a.3.p2.v92g] of a term and of its mirror are conjugate at opposite loop momenta, once the limit `δ → 0⁺` exists.
-/

namespace DISFact

open Chain DISFact.GE CtGraphs MeasureTheory Filter
open scoped Topology ComplexConjugate

section Region

variable {nf : ℕ}

/-- **[R.15a.3.p2.v230]** The hard-part substitution [RG.11.d4] composed with `σ`, plain index types. -/
def projSub (S : Finset (Fin (12 / 2 + 1 - 5))) (σ : Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale) :
    Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale :=
  let h : Fin (12 / 2 + 1 - 5) → Fin (12 / 2 + 1 - 5) → CompScale :=
    fun j k => if j = k then (if j ∈ S then CompScale.collinear else ⟨1, 1, 1⟩) else ⟨0, 0, 0⟩
  fun j k => ⟨∑ m, (h j m).plus * (σ m k).plus, ∑ m, (h j m).minus * (σ m k).minus, ∑ m, (h j m).perp * (σ m k).perp⟩

/-- **[R.15a.3.p2.v230]** Inflow loops [RG.11.d3] on `vertexRightQ a f`, plain index type. -/
def inflowR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) (A : Finset (Fin 5)) : Finset (Fin (12 / 2 + 1 - 5)) :=
  inflowLoops t.route A

/-- **[R.15a.3.p2.v230]** Inflow loops [RG.11.d3] on `vertexLeftQ a f`, plain index type. -/
def inflowL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) (A : Finset (Fin 5)) : Finset (Fin (12 / 2 + 1 - 5)) :=
  inflowLoops t.route A

/-- **[R.15a.3.p2.v230a]** The inflow loops of the two regions are those of the mirror. -/
theorem inflow_mirror (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (A : Finset (Fin 5)) (hA : A = {0} ∨ A = {0, 3}) :
    inflowL (rightMirror a f t) A = inflowR t A := by
  rcases hA with rfl | rfl
  · have e1 : inflowL (rightMirror a f t) {0} = Finset.univ.filter fun j => coefL (rightMirror a f t) 3 j ≠ 0 :=
      inflowLoops_vertexLeftQ_target a f (rightMirror a f t).route
    have e2 : inflowR t {0} = Finset.univ.filter fun j => coefR t 2 j ≠ 0 := inflowLoops_vertexRightQ_target a f t.route
    have p : coefR t 2 = -coefR t 1 := t.route.pair_loop (1 : Fin 12)
    have c : coefL (rightMirror a f t) 3 = -coefR t 1 := (rightMirror_coeffs a f t 3).1
    rw [e1, e2, c, p]
  · have e1 : inflowL (rightMirror a f t) {0, 3} = Finset.univ := inflowLoops_vertexLeftQ_targetVertex a f (rightMirror a f t).route
    have e2 : inflowR t {0, 3} = Finset.univ := inflowLoops_vertexRightQ_targetVertex a f t.route
    rw [e1, e2]

/-- **[R.15a.3.p2.v230b]** The substitutions of a region term on `vertexRightQ a f`. -/
theorem region_subR {a : Bool} {f : Fin nf} (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) (t : Term (vertexRightQ a f)) :
    (∀ v, vsubR (pairRegionTerm p A t) v = if v ∈ A then vsubR t v else projSub (inflowR t A) (vsubR t v)) ∧
      ∀ h, lsubR (pairRegionTerm p A t) h =
        if chiVtx h ∉ A ∧ chiVtx (chiPairR h) ∉ A then projSub (inflowR t A) (lsubR t h) else lsubR t h :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **[R.15a.3.p2.v230b]** The substitutions of a region term on `vertexLeftQ a f`. -/
theorem region_subL {a : Bool} {f : Fin nf} (p : PairProj (vertexLeftQ a f)) (A : Finset (Fin 5)) (t : Term (vertexLeftQ a f)) :
    (∀ v, vsubL (pairRegionTerm p A t) v = if v ∈ A then vsubL t v else projSub (inflowL t A) (vsubL t v)) ∧
      ∀ h, lsubL (pairRegionTerm p A t) h =
        if chiVtx h ∉ A ∧ chiVtx (chiPairL h) ∉ A then projSub (inflowL t A) (lsubL t h) else lsubL t h :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **[R.15a.3.p2.v230c]** The two regions are stable under the vertex map, and `χ` exchanges the ends of a line. -/
theorem region_nu (A : Finset (Fin 5)) (hA : A = {0} ∨ A = {0, 3}) :
    (∀ v, rightNu v ∈ A ↔ v ∈ A) ∧ ∀ h, (chiVtx (rightChi h) ∉ A ∧ chiVtx (chiPairR (rightChi h)) ∉ A) ↔
      (chiVtx h ∉ A ∧ chiVtx (chiPairL h) ∉ A) := by
  rcases hA with rfl | rfl <;> constructor <;> decide +kernel

/-- **[R.15a.3.p2.v230d]** The marks [RG.11.d6] of a region term, on any graph. -/
theorem region_gnum_eq {Γ : CutGraph nf} (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ) (h : Fin Γ.g.nH) (P : Prop)
    [Decidable P] (g : GluonNum) (hP : (h ∈ hardAttach Γ A ∧ Γ.g.field h = .gluon) ↔ P) (hg : t.gnum h = g) :
    (pairRegionTerm p A t).gnum h = if P then .kGluon else g := by
  subst hg
  change (kGluonsExcept A ∅ (onShellHard (momProj A t))).gnum h = _
  unfold kGluonsExcept
  refine if_congr ?_ rfl rfl
  simp only [Finset.notMem_empty, not_false_eq_true, and_true]
  exact hP

/-- **[R.15a.3.p2.v230d]** The gluon marks [RG.11.d6]: the gluon attachments of the two graphs correspond. -/
theorem region_gnum (a : Bool) (f : Fin nf) (A : Finset (Fin 5)) (hA : A = {0} ∨ A = {0, 3}) (h : Fin 12) :
    (rightPsi h ∈ hardAttach (vertexRightQ a f) A ∧ (vertexRightQ a f).g.field (rightPsi h) = .gluon) ↔
      (h ∈ hardAttach (vertexLeftQ a f) A ∧ (vertexLeftQ a f).g.field h = .gluon) := by
  rcases hA with rfl | rfl <;> cases a <;> fin_cases h <;> simp [hardAttach, rightPsi, FieldKind.dual]

/-- **[R.15a.3.p2.v230e]** The fields of a region term that are those of the term, on any graph; the last clause is the
body of [RG.11.d7].

Old → new (B137 (A), project lead 2026-12-27): last clause, old: `if t.pairProj.isEmpty then [p] else t.pairProj`. -/
theorem region_same {Γ : CutGraph nf} (p : PairProj Γ) (A : Finset (Fin Γ.g.nV)) (t : Term Γ) :
    (pairRegionTerm p A t).kin = t.kin ∧ (pairRegionTerm p A t).route = t.route ∧ (pairRegionTerm p A t).ins = t.ins ∧
      (pairRegionTerm p A t).blobMap = t.blobMap ∧ (pairRegionTerm p A t).pdfCt = t.pdfCt ∧ (pairRegionTerm p A t).uvSub = t.uvSub ∧
      (pairRegionTerm p A t).res = t.res ∧ (pairRegionTerm p A t).leadingPower = true ∧
      (pairRegionTerm p A t).pairProj = if t.pairProj.any (sharesEnd p) then t.pairProj else p :: t.pairProj :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[R.15a.3.p2.v230e]** The on-shell loop [RG.11.d13] on `vertexRightQ a f`, plain index type. -/
def hplusR {a : Bool} {f : Fin nf} (t : Term (vertexRightQ a f)) : Option (Fin (12 / 2 + 1 - 5)) := t.hardPlus

/-- **[R.15a.3.p2.v230e]** The on-shell loop [RG.11.d13] on `vertexLeftQ a f`, plain index type. -/
def hplusL {a : Bool} {f : Fin nf} (t : Term (vertexLeftQ a f)) : Option (Fin (12 / 2 + 1 - 5)) := t.hardPlus

/-- **[R.15a.3.p2.v230e]** On-shell loop of the mirror of an explicit term. -/
theorem hplus_mk (a : Bool) (f : Fin nf) (k : Kin nf) (r : GE.MomentumRouting (vertexRightQ a f)) (v l i g c q u) (b)
    (h : Option (Fin (12 / 2 + 1 - 5))) (w m) :
    hplusL (rightMirror a f (Term.mk (Γ := vertexRightQ a f) k r v l i g c q u b h w m)) = h := rfl

/-- **[R.15a.3.p2.v230e]** Power flag of the mirror of an explicit term. -/
theorem lp_mk (a : Bool) (f : Fin nf) (k : Kin nf) (r : GE.MomentumRouting (vertexRightQ a f)) (v l i g c q u) (b h)
    (w : Bool) (m) :
    (rightMirror a f (Term.mk (Γ := vertexRightQ a f) k r v l i g c q u b h w m)).leadingPower = w := rfl

/-- **[R.15a.3.p2.v230e]** Blob map of the mirror of an explicit term. -/
theorem blobMap_mk (a : Bool) (f : Fin nf) (k : Kin nf) (r : GE.MomentumRouting (vertexRightQ a f)) (v l i g c q u)
    (b : Option (Fin 12)) (h w m) :
    (rightMirror a f (Term.mk (Γ := vertexRightQ a f) k r v l i g c q u b h w m)).blobMap = b.map rightPsi := rfl

/-- **[R.15a.3.p2.v230e]** Kinematics of the mirror. -/
theorem mirror_kin (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).kin = { s.kin with T := barTarget s.kin.T } := rfl

/-- **[R.15a.3.p2.v230e]** Routing of the mirror. -/
theorem mirror_route (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).route = rightMirrorRoute a f s.route := rfl

/-- **[R.15a.3.p2.v230e]** Insertions of the mirror. -/
theorem mirror_ins (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    ∀ e : Fin 12, (rightMirror a f s).ins e = barM (s.ins (rightPsi e)) := fun _ => rfl

/-- **[R.15a.3.p2.v230e]** On-shell loop of the mirror. -/
theorem mirror_hplus (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    hplusL (rightMirror a f s) = hplusR s :=
  match s with
  | ⟨k, r, v, l, i, g, c, q, u, b, h, w, m⟩ => hplus_mk a f k r v l i g c q u b h w m

/-- **[R.15a.3.p2.v230e]** Power flag of the mirror. -/
theorem mirror_lp (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).leadingPower = s.leadingPower :=
  match s with
  | ⟨k, r, v, l, i, g, c, q, u, b, h, w, m⟩ => lp_mk a f k r v l i g c q u b h w m

/-- **[R.15a.3.p2.v230e]** No PDF counterterm and no UV subtraction on the mirror. -/
theorem mirror_none (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).pdfCt = none ∧ (rightMirror a f s).uvSub = [] := ⟨rfl, rfl⟩

/-- **[R.15a.3.p2.v230e]** Pair projections of the mirror. -/
theorem mirror_pairProj (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).pairProj = s.pairProj.map (mirrorPair a f) := rfl

/-- **[R.15a.3.p2.v230e]** Blob map of the mirror. -/
theorem mirror_blobMap (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).blobMap = (show Option (Fin 12) from s.blobMap).map rightPsi :=
  match s with
  | ⟨k, r, v, l, i, g, c, q, u, b, h, w, m⟩ => blobMap_mk a f k r v l i g c q u b h w m

/-- **[R.15a.3.p2.v230e]** No residue rule on the mirror. -/
theorem mirror_res (a : Bool) (f : Fin nf) (s : Term (vertexRightQ a f)) :
    (rightMirror a f s).res = fun _ => none := rfl

/-- **[R.15a.3.p2.v230e]** Kinematics. -/
theorem region_mirror_kin (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) :
    (rightMirror a f (pairRegionTerm p A t)).kin = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).kin := by
  rw [mirror_kin, (region_same p A t).1, (region_same (mirrorPair a f p) A (rightMirror a f t)).1, mirror_kin]

/-- **[R.15a.3.p2.v230f]** Routing. -/
theorem region_mirror_route (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) :
    (rightMirror a f (pairRegionTerm p A t)).route = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).route := by
  rw [mirror_route, (region_same p A t).2.1, (region_same (mirrorPair a f p) A (rightMirror a f t)).2.1, mirror_route]

/-- **[R.15a.3.p2.v230g]** Substitutions. -/
theorem region_mirror_sub (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5))
    (hA : A = {0} ∨ A = {0, 3}) :
    vsubL (rightMirror a f (pairRegionTerm p A t)) = vsubL (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)) ∧
      lsubL (rightMirror a f (pairRegionTerm p A t)) = lsubL (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)) := by
  obtain ⟨n1, n2⟩ := region_nu A hA
  have i := inflow_mirror a f t A hA
  have v : vsubL (rightMirror a f (pairRegionTerm p A t)) = vsubL (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)) := by
    funext v
    have e : ∀ s : Term (vertexRightQ a f), vsubL (rightMirror a f s) v = vsubR s (rightNu v) := fun _ => rfl
    rw [e, (region_subR p A t).1, (region_subL _ A _).1, e, i]
    exact if_congr (n1 v) rfl rfl
  have l : lsubL (rightMirror a f (pairRegionTerm p A t)) = lsubL (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)) := by
    funext k
    have e : ∀ s : Term (vertexRightQ a f), lsubL (rightMirror a f s) k = lsubR s (rightChi k) := fun _ => rfl
    rw [e, (region_subR p A t).2, (region_subL _ A _).2, e, i]
    exact if_congr (n2 k) rfl rfl
  exact ⟨v, l⟩

/-- **[R.15a.3.p2.v230h]** Insertions. -/
theorem region_mirror_ins (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) :
    (rightMirror a f (pairRegionTerm p A t)).ins = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).ins := by
  have r1 := (region_same p A t).2.2.1
  have r2 := (region_same (mirrorPair a f p) A (rightMirror a f t)).2.2.1
  have e1 : ∀ e : Fin 12, (rightMirror a f (pairRegionTerm p A t)).ins e = (rightMirror a f t).ins e := fun e => by
    rw [mirror_ins a f (pairRegionTerm p A t) e, mirror_ins a f t e, r1]
  exact (funext e1).trans r2.symm

/-- **[R.15a.3.p2.v230i]** Gluon marks. -/
theorem region_mirror_gnum (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5))
    (hA : A = {0} ∨ A = {0, 3}) :
    (rightMirror a f (pairRegionTerm p A t)).gnum = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).gnum := by
  classical
  funext e
  have m : ∀ s : Term (vertexRightQ a f), (rightMirror a f s).gnum e = s.gnum (rightPsi e) := fun _ => rfl
  have e1 : (pairRegionTerm p A t).gnum (rightPsi e) =
      if (e ∈ hardAttach (vertexLeftQ a f) A ∧ (vertexLeftQ a f).g.field e = .gluon) then .kGluon else t.gnum (rightPsi e) :=
    region_gnum_eq p A t (rightPsi e) (e ∈ hardAttach (vertexLeftQ a f) A ∧ (vertexLeftQ a f).g.field e = .gluon)
      (t.gnum (rightPsi e)) (region_gnum a f A hA e) rfl
  have e2 : (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).gnum e =
      if (e ∈ hardAttach (vertexLeftQ a f) A ∧ (vertexLeftQ a f).g.field e = .gluon) then .kGluon else t.gnum (rightPsi e) :=
    region_gnum_eq (mirrorPair a f p) A (rightMirror a f t) e
      (e ∈ hardAttach (vertexLeftQ a f) A ∧ (vertexLeftQ a f).g.field e = .gluon) (t.gnum (rightPsi e)) Iff.rfl (m t)
  exact (m _).trans (e1.trans e2.symm)

/-- **[R.15a.3.p2.v230j1]** The test [RG.11.d7d] is invariant under the mirror. -/
theorem sharesEnd_mirrorPair (a : Bool) (f : Fin nf) (p q : PairProj (vertexRightQ a f)) :
    sharesEnd (mirrorPair a f p) (mirrorPair a f q) = sharesEnd p q := by
  have k : ∀ x y : Fin 12, rightPsi x = rightPsi y ↔ x = y := fun x y => rightPsiEquiv.injective.eq_iff
  have o : ∀ A B C D : Prop, (D ∨ C ∨ B ∨ A) ↔ (A ∨ B ∨ C ∨ D) := fun A B C D => by tauto
  unfold sharesEnd
  cases p <;> cases q <;>
    exact decide_eq_decide.mpr ((or_congr (k _ _) (or_congr (k _ _) (or_congr (k _ _) (k _ _)))).trans (o _ _ _ _))

/-- **[R.15a.3.p2.v230j]** Pair projections. -/
theorem region_mirror_pairProj (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) :
    (rightMirror a f (pairRegionTerm p A t)).pairProj = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).pairProj := by
  rw [mirror_pairProj, (region_same p A t).2.2.2.2.2.2.2.2, (region_same (mirrorPair a f p) A (rightMirror a f t)).2.2.2.2.2.2.2.2,
    mirror_pairProj]
  have k : (t.pairProj.map (mirrorPair a f)).any (sharesEnd (mirrorPair a f p)) = t.pairProj.any (sharesEnd p) := by
    rw [List.any_map]
    exact congrArg (fun g => t.pairProj.any g) (funext fun q => sharesEnd_mirrorPair a f p q)
  rw [k]
  split_ifs <;> rfl

/-- **[R.15a.3.p2.v230k]** Blob map. -/
theorem region_mirror_blobMap (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) :
    (rightMirror a f (pairRegionTerm p A t)).blobMap = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).blobMap := by
  rw [mirror_blobMap, (region_same p A t).2.2.2.1, (region_same (mirrorPair a f p) A (rightMirror a f t)).2.2.2.1, mirror_blobMap]

/-- **[R.15a.3.p2.v230l]** On-shell loop. -/
theorem region_mirror_hardPlus (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5))
    {o u : Fin (12 / 2 + 1 - 5)} (h : OneCut t (5 : Fin 12) o u)
    (h' : OneCut (rightMirror a f t) (7 : Fin 12) o u) :
    hplusL (rightMirror a f (pairRegionTerm p A t)) = hplusL (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)) := by
  have e1 : hplusR (pairRegionTerm p A t) = some o := h.region_hardPlus p A
  have e2 : hplusL (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)) = some o := h'.region_hardPlus (mirrorPair a f p) A
  rw [mirror_hplus, e1, e2]

/-- **[R.15a.3.p2.v230m]** The remaining fields. -/
theorem region_mirror_rest (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5)) :
    (rightMirror a f (pairRegionTerm p A t)).pdfCt = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).pdfCt ∧ (rightMirror a f (pairRegionTerm p A t)).uvSub = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).uvSub ∧
      (rightMirror a f (pairRegionTerm p A t)).leadingPower = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).leadingPower ∧
      (rightMirror a f (pairRegionTerm p A t)).res = (pairRegionTerm (mirrorPair a f p) A (rightMirror a f t)).res := by
  obtain ⟨-, -, -, -, r1, r2, r3, r4, -⟩ := region_same (mirrorPair a f p) A (rightMirror a f t)
  rw [r1, r2, r3, r4, (mirror_none a f _).1, (mirror_none a f _).2, (mirror_none a f t).1, (mirror_none a f t).2, mirror_lp, mirror_res, mirror_res]
  exact ⟨rfl, rfl, (region_same p A t).2.2.2.2.2.2.2.1, rfl⟩

/-- **[R.15a.3.p2.v231] The mirror of a region term** [R.15a.3.p2.v92a] is the region term of the mirror, regions `{0}` and `{0, 3}`,
with the mirrored pair (`.quark 0 1 ↦ .quark 0 1`, `.quark 0 3 ↦ .quark 2 1`). -/
theorem rightMirror_region (a : Bool) (f : Fin nf) (t : Term (vertexRightQ a f)) (p : PairProj (vertexRightQ a f)) (A : Finset (Fin 5))
    (hA : A = {0} ∨ A = {0, 3})
    {o u : Fin (12 / 2 + 1 - 5)} (h : OneCut t (5 : Fin 12) o u)
    (h' : OneCut (rightMirror a f t) (7 : Fin 12) o u) :
    rightMirror a f (pairRegionTerm p A t) = pairRegionTerm (mirrorPair a f p) A (rightMirror a f t) := by
  obtain ⟨v, l⟩ := region_mirror_sub a f t p A hA
  obtain ⟨r1, r2, r3, r4⟩ := region_mirror_rest a f t p A
  exact term_eq_of_fields (region_mirror_kin a f t p A) (region_mirror_route a f t p A) v l (region_mirror_ins a f t p A)
    (region_mirror_gnum a f t p A hA) r1 (region_mirror_pairProj a f t p A) r2 (region_mirror_blobMap a f t p A)
    (region_mirror_hardPlus a f t p A h h') r3 r4

end Region

section Frame

variable {th : QCDTheory}

/-- **[R.15a.3.p2.v232]** The damped `y` integral of a reflected conjugate integrand, with a real factor, once the limit exists. -/
theorem limUnder_damped_conj {F G : ℝ → ℂ} (k : ℝ) (h : ∀ y, F y = conj (G (-y)))
    (hl : ∃ c, Tendsto (fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G y) (𝓝[>] (0 : ℝ)) (𝓝 c)) :
    limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * ((k : ℂ) * F y)) =
        conj (limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * ((k : ℂ) * G y))) := by
  obtain ⟨c, hc⟩ := hl
  have e1 : ∀ δ : ℝ, ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * ((k : ℂ) * G y) =
      (k : ℂ) * ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G y := fun δ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  have e2 : ∀ δ : ℝ, ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * ((k : ℂ) * F y) =
      conj ((k : ℂ) * ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * G y) := fun δ => by
    rw [← e1, ← integral_conj, ← integral_neg_eq_self]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [h, neg_neg, map_mul, map_inv₀, map_sub, map_one, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg,
      neg_mul]
  simp only [e1, e2]
  have t := hc.const_mul (k : ℂ)
  rw [t.limUnder_eq]
  exact ((Complex.continuous_conj.tendsto _).comp t).limUnder_eq

/-- **[R.15a.3.p2.v232a]** The opposite light-front loop momenta, plain index type. -/
def negLF (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) : Fin (12 / 2 + 1 - 5) → LF.Momentum := fun j => -ℓ j

/-- **[R.15a.3.p2.v232a]** `frameLoops` with the plain index type. -/
def frameFun (o u : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ) :
    Fin (12 / 2 + 1 - 5) → LC :=
  fun j => if j = o then ⟨P, (ℓ o).1, (ℓ o).2⟩ else ⟨y, (ℓ u).1, v⟩

/-- **[R.15a.3.p2.v232a]** Opposite loop momenta in the frame. -/
theorem negL_frameFun (o u : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (P y : ℝ) :
    negL (frameFun o u ℓ v P y) = frameFun o u (negLF ℓ) (-v) (-P) (-y) := by
  funext j
  by_cases h : j = o
  · simp only [negL, negLoops, frameFun, h, ite_true, lcNeg, negLF, Prod.fst_neg, Prod.snd_neg]
  · simp only [negL, negLoops, frameFun, h, ite_false, lcNeg, negLF, Prod.fst_neg]

/-- **[R.15a.3.p2.v232b]** The integrand of the frame values at `ε = 0`, `l_reg² = 0`, on `vertexLeftQ a f`. -/
noncomputable def framePre {a : Bool} {f : Fin th.nf} (t : Term (vertexLeftQ a f)) (o u : Fin (12 / 2 + 1 - 5))
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η P y : ℝ) : ℂ :=
  let D : Fin (12 / 2 + 1 - 5) → ℤ := Pi.single u 1
  preIntegrandD t ⟨D, frameFun o u ℓ v P y, 0, true⟩ η (4 - 2 * 0)

/-- **[R.15a.3.p2.v232b]** The limit `δ → 0⁺` of the damped `y` integral exists (from [R.15a.3.p2.v104b] on the Left). -/
def FrameLimit {a : Bool} {f : Fin th.nf} (t : Term (vertexLeftQ a f)) (o u : Fin (12 / 2 + 1 - 5))
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η P : ℝ) : Prop :=
  ∃ c, Tendsto (fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ * framePre t o u ℓ v η P y) (𝓝[>] (0 : ℝ)) (𝓝 c)

/-- **[R.15a.3.p2.v232c]** The conjugation identity of [GE.E26] on a term: the hypothesis of the frame lemmas, given by
[R.15a.3.p2.v225]–[R.15a.3.p2.v227b]. -/
def PreConj {a : Bool} {f : Fin th.nf} (t : Term (vertexRightQ a f)) (u : Fin (12 / 2 + 1 - 5)) (η : ℝ) : Prop :=
  ∀ L : Fin (12 / 2 + 1 - 5) → LC,
    let D : Fin (12 / 2 + 1 - 5) → ℤ := Pi.single u 1
    let H : HardSplit (vertexRightQ a f) := ⟨D, L, 0, true⟩
    preIntegrandD t H η (4 - 2 * 0) = conj (preIntegrandD (rightMirror a f t) (rightSplit H) η (4 - 2 * 0))

/-- **[R.15a.3.p2.v232d]** The integrand on the Right graph. -/
theorem framePre_conj {a : Bool} {f : Fin th.nf} (t : Term (vertexRightQ a f)) (o u : Fin (12 / 2 + 1 - 5))
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η P : ℝ) (h : PreConj t u η) (y : ℝ) :
    (let D : Fin (12 / 2 + 1 - 5) → ℤ := Pi.single u 1
      let H : HardSplit (vertexRightQ a f) := ⟨D, frameFun o u ℓ v P y, 0, true⟩
      preIntegrandD t H η (4 - 2 * 0)) = conj (framePre (rightMirror a f t) o u (negLF ℓ) (-v) η (-P) (-y)) := by
  refine (h (frameFun o u ℓ v P y)).trans (congrArg conj ?_)
  unfold framePre
  rw [← negL_frameFun]
  rfl

/-- **[R.15a.3.p2.v233]** The mirror at the cut line: opposite outer coefficient, same coefficient of `q`, same `q`. -/
theorem rightMirror_cut (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (o : Fin (12 / 2 + 1 - 5)) :
    coefL (rightMirror a f t) 7 o = -coefR t 5 o ∧ (rightMirror a f t).route.qCoeff (7 : Fin 12) = t.route.qCoeff (5 : Fin 12) ∧
      (rightMirror a f t).kin.q = t.kin.q ∧ (rightMirror a f t).factorTerm.kin.q = t.factorTerm.kin.q := by
  refine ⟨?_, (rightMirror_coeffs a f t 7).2.2.2.1, (rightMirror_coeffs a f t 7).2.2.2.2, ?_⟩
  · rw [(rightMirror_coeffs a f t 7).1]; rfl
  · rw [rightMirror_factorTerm]; exact (rightMirror_coeffs a f t.factorTerm 7).2.2.2.2

/-- **[R.15a.3.p2.v233a]** The hard one-cut value [R.15a.3.p2.v92g] in plain index types. -/
theorem hardFrameValue_plain {a : Bool} {f : Fin th.nf} (o u : Fin (12 / 2 + 1 - 5)) (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum)
    (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) :
    (∀ t : Term (vertexLeftQ a f), hardFrameValue t (7 : Fin 12) o u ℓ 0 0 v η = ((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹ *
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
        ((LF.cutFactor (t.route.qCoeff (7 : Fin 12) * t.factorTerm.kin.q.minus) : ℂ) *
          framePre t o u ℓ v η (-(coefL t 7 o * (t.route.qCoeff (7 : Fin 12) * t.factorTerm.kin.q.plus))) y)) ∧
    ∀ t : Term (vertexRightQ a f), hardFrameValue t (5 : Fin 12) o u ℓ 0 0 v η = ((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹ *
      limUnder (𝓝[>] (0 : ℝ)) fun δ : ℝ => ∫ y : ℝ, (1 - ((δ * y : ℝ) : ℂ) * Complex.I)⁻¹ *
        ((LF.cutFactor (t.route.qCoeff (5 : Fin 12) * t.factorTerm.kin.q.minus) : ℂ) *
          (let D : Fin (12 / 2 + 1 - 5) → ℤ := Pi.single u 1
            let H : HardSplit (vertexRightQ a f) :=
              ⟨D, frameFun o u ℓ v (-(coefR t 5 o * (t.route.qCoeff (5 : Fin 12) * t.factorTerm.kin.q.plus))) y, 0, true⟩
            preIntegrandD t H η (4 - 2 * 0))) :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- **[R.15a.3.p2.v234] The hard one-cut value of a Right term is the conjugate of that of its mirror** at `−ℓ`, `−v`. -/
theorem hardFrameValue_conj (a : Bool) (f : Fin th.nf) (t : Term (vertexRightQ a f)) (o u : Fin (12 / 2 + 1 - 5))
    (ℓ : Fin (12 / 2 + 1 - 5) → LF.Momentum) (v : EuclideanSpace ℝ (Fin 2)) (η : ℝ) (h : PreConj t u η)
    (hl : FrameLimit (rightMirror a f t) o u (negLF ℓ) (-v) η
      (coefR t 5 o * (t.route.qCoeff (5 : Fin 12) * t.factorTerm.kin.q.plus))) :
    hardFrameValue t (5 : Fin 12) o u ℓ 0 0 v η = conj (hardFrameValue (rightMirror a f t) (7 : Fin 12) o u (negLF ℓ) 0 0 (-v) η) := by
  obtain ⟨c1, c2, -, c4⟩ := rightMirror_cut a f t o
  refine ((hardFrameValue_plain o u ℓ v η).2 t).trans (Eq.trans ?_
    (congrArg conj ((hardFrameValue_plain o u (negLF ℓ) (-v) η).1 (rightMirror a f t))).symm)
  have hp : conj (((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹) = ((2 * Real.pi : ℂ) ^ (4 * (12 / 2 + 1 - 5)))⁻¹ := by
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_ofReal, map_ofNat]
  rw [map_mul, hp, c1, c2, c4, Int.cast_neg, neg_mul, neg_neg]
  refine congrArg (_ * ·) (limUnder_damped_conj _ (fun y => ?_) hl)
  refine (framePre_conj t o u ℓ v η _ h y).trans ?_
  rw [neg_neg]

end Frame

end DISFact
