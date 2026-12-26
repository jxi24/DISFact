import DISFact.Assembly.RelabelFlat
import DISFact.Graphs.BridgeGggFour

/-!
# [R.15a.3.p2.v59j]–[R.15a.3.p2.v59p] The chain factors when the gluon representative flips (V6)

The gluon terms [GE.E23a] read at `pair h` are those at `h` with the ends swapped, up to signs
moved between `(-k)̸` and `k̸` ([R.15a.3.p2.v59l]), if the line has one momentum substitution and at
most one K-gluon mark. With the relation `FRel` of [R.15a.3.p2.v59h] the chain factors [GE.E24f] of
a term of `Γ.relabel σV σH` along the mapped chain are related to those of the pulled-back term
([R.15a.3.p2.v59p]), whichever end of the gluon line is the representative.
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v59j]** The hard split of the relabelled graph, read on `Γ` (same loops). -/
abbrev HardSplit.unrelabel (H : HardSplit (Γ.relabel σV σH)) : HardSplit Γ :=
  ⟨H.dir, H.loops, H.lsq, H.extra⟩

/-- **[R.15a.3.p2.v59j]** The propagator momentum [GE.12c] of any term transports. -/
theorem propMom_unrelabel_term (t : Term (Γ.relabel σV σH)) (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    t.propMom (σH h) L = t.unrelabel.propMom h L := rfl

/-- **[R.15a.3.p2.v59j]** The regulated coefficient [GE.E21a] of any term transports. -/
theorem ltCoeff_unrelabel_term (t : Term (Γ.relabel σV σH)) (dir : Fin Γ.g.loops → ℤ)
    (h : Fin Γ.g.nH) : ltCoeff t dir (σH h) = ltCoeff t.unrelabel dir h := rfl

/-- **[R.15a.3.p2.v59j]** The gluon terms [GE.E23a] of any term transport at the image of a
half-edge. -/
theorem gluonTermsD_unrelabel_term (t : Term (Γ.relabel σV σH))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (h : Fin Γ.g.nH) :
    gluonTermsD t H η (σH h) = gluonTermsD t.unrelabel H.unrelabel η h := by
  have h1 : (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := by
    rw [relabel_pair]
  have hp : t.propMom (σH h) H.loops = t.unrelabel.propMom h H.loops := rfl
  have hl : ltCoeff t H.dir (σH h) = ltCoeff t.unrelabel H.dir h := rfl
  have g1 : t.gnum (σH h) = t.unrelabel.gnum h := rfl
  have g2 : t.gnum (σH (Γ.g.pair h)) = t.unrelabel.gnum (Γ.g.pair h) := rfl
  have hk : t.kin = t.unrelabel.kin := rfl
  have hv : ∀ a L, t.vertexMom (σH a) L = t.unrelabel.vertexMom a L := fun a L => by
    simp only [Term.vertexMom, relabel_vtx]
    rfl
  have hw : ∀ a, vtxLtCoeff t H.dir (σH a) = vtxLtCoeff t.unrelabel H.dir a := fun a => by
    simp only [vtxLtCoeff, hv]
    rfl
  simp only [gluonTermsD, h1, relabel_vtx, relabel_side, isCut_relabel, sqD, momLine, vtxLine,
    vtxLineRev, hp, hl, hv, hw, g1, g2, hk]

/-- **[R.15a.3.p2.v59j]** The quark line [GE.E22] of any term without residue rules transports. -/
theorem quarkLineD_unrelabel_term (t : Term (Γ.relabel σV σH)) (hres : ∀ h, t.res h = none)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (h : Fin Γ.g.nH) :
    quarkLineD t H η (σH h) = quarkLineD t.unrelabel H.unrelabel η h := by
  have h1 : (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := by
    rw [relabel_pair]
  have hp : ∀ a, t.propMom (σH a) H.loops = t.unrelabel.propMom a H.loops := fun _ => rfl
  have hl : ∀ a, ltCoeff t H.dir (σH a) = ltCoeff t.unrelabel H.dir a := fun _ => rfl
  have hi : ∀ a, t.ins (σH a) = t.unrelabel.ins a := fun _ => rfl
  have hr' : ∀ a, t.res (σH a) = none := fun a => hres (σH a)
  have hr : t.unrelabel.res h = none := congrArg (Option.map LineRes.unrelabel) (hr' h)
  simp only [quarkLineD, h1, relabel_vtx, relabel_kind, relabel_side, isCut_relabel, sqD, momLine,
    hr, hr', hi]
  cases Γ.side (Γ.g.vtx h) <;> simp only [Bool.false_eq_true, ite_true, ite_false, hp, hl] <;> rfl

section Flip

/-- **[R.15a.3.p2.v59k]** The propagator momentum at the other end of a line is the negative. -/
theorem propMom_pair_term (u : Term Γ) (h : Fin Γ.g.nH)
    (hs : u.lsub (Γ.g.pair h) = u.lsub h) (L : FullLoop Γ) :
    u.propMom (Γ.g.pair h) L = lcNeg (u.propMom h L) := by
  simp only [Term.propMom, hs, lineMomentum, u.route.pair_loop, u.route.pair_q, lcAdd, zlin,
    lcZsmul, lcNeg, Pi.neg_apply, Int.cast_neg, neg_mul, neg_smul, Finset.sum_neg_distrib, neg_add]

/-- **[R.15a.3.p2.v59k]** The regulated coefficient at the other end of a line. -/
theorem ltCoeff_pair_term (u : Term Γ) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH)
    (hs : u.lsub (Γ.g.pair h) = u.lsub h) :
    ltCoeff u dir (Γ.g.pair h) = -ltCoeff u dir h := by
  simp only [ltCoeff, propMom_pair_term u h hs, lcNeg, PiLp.neg_apply]
  push_cast
  ring

/-- **[R.15a.3.p2.v59k]** The slashed vector of a negated momentum. -/
theorem cvec_lcNeg_eq (k : LC) : cvec (lcNeg k) = -cvec k := by
  funext μ
  fin_cases μ <;> simp [cvec, lcNeg, LC.toMink] <;> ring

/-- **[R.15a.3.p2.v59k]** `n·(-k) = -(n·k)`. -/
theorem dot_lcNeg_right (n k : LC) : LC.dot n (lcNeg k) = -LC.dot n k := by
  simp only [LC.dot, lcNeg, inner_neg_right]
  ring

/-- **[R.15a.3.p2.v59k]** The squared momentum [GE.E21c] is that of the line. -/
theorem sqD_pair_term (u : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH)
    (hs : u.lsub (Γ.g.pair h) = u.lsub h) : sqD u H (Γ.g.pair h) = sqD u H h := by
  have hd : ∀ k : LC, LC.dot (lcNeg k) (lcNeg k) = LC.dot k k := fun k => by
    simp only [LC.dot, lcNeg, inner_neg_right, inner_neg_left]
    ring
  simp only [sqD, propMom_pair_term u h hs, ltCoeff_pair_term u H.dir h hs, hd, neg_sq]

/-- **[R.15a.3.p2.v59l]** Relation of two gluon ends [GE.E23], with a sign `s`. -/
def EndRel (e : Equiv.Perm ℕ) (s : ℂ) : GEnd → GEnd → Prop
  | .label, .label => s = 1
  | .lin a, .lin b => FRel e s a b
  | _, _ => False

/-- **[R.15a.3.p2.v59l]** Relation of two gluon terms: same coefficient, ends related with one
sign. -/
def EntRel (e : Equiv.Perm ℕ) (x y : ℂ × GEnd × GEnd) : Prop :=
  ∃ s : ℂ, (s = 1 ∨ s = -1) ∧ y.1 = x.1 ∧ EndRel e s x.2.1 y.2.1 ∧ EndRel e s x.2.2 y.2.2

/-- **[R.15a.3.p2.v59l]** A gluon term with its ends swapped. -/
def swapEnds (x : ℂ × GEnd × GEnd) : ℂ × GEnd × GEnd := (x.1, x.2.2, x.2.1)

/-- **[R.15a.3.p2.v59l]** A single slashed vector is related to itself. -/
theorem FRel.vec (e : Equiv.Perm ℕ) (c : ℂ) (v : Fin 4 → ℂ) :
    FRel e 1 [(c, [Atom.vec v])] [(c, [Atom.vec v])] :=
  FRel.refl _ (by simp)

/-- **[R.15a.3.p2.v59l]** A slashed momentum is related to itself. -/
theorem FRel.mom (e : Equiv.Perm ℕ) (v : Fin 4 → ℂ) (c : ℂ) :
    FRel e 1 [(1, [Atom.vec v]), (c, [Atom.lT])] [(1, [Atom.vec v]), (c, [Atom.lT])] :=
  FRel.refl _ (by simp)

/-- **[R.15a.3.p2.v59l]** `k̸` against `(-k)̸`: related with the sign `-1`. -/
theorem FRel.mom_neg (e : Equiv.Perm ℕ) (v : Fin 4 → ℂ) (c : ℂ) :
    FRel e (-1) [(1, [Atom.vec v]), (c, [Atom.lT])] [(1, [Atom.vec (-v)]), (-c, [Atom.lT])] :=
  ⟨[(1, [Atom.vec (v, true)]), (c, [Atom.lT])],
    by simp [ftTw, Atom.tw, wsg, Atom.sg], by simp [ftTw, Atom.tw, wsg, Atom.sg, sSgn, sVec]⟩

/-- **[R.15a.3.p2.v59l]** `k̸` against `-(-k)̸`: related with the sign `1`. -/
theorem FRel.mom_neg_neg (e : Equiv.Perm ℕ) (v : Fin 4 → ℂ) (c : ℂ) :
    FRel e 1 [(1, [Atom.vec v]), (c, [Atom.lT])]
      (fsmul (-1) [(1, [Atom.vec (-v)]), (-c, [Atom.lT])]) :=
  ⟨[(1, [Atom.vec (v, true)]), (c, [Atom.lT])],
    by simp [ftTw, Atom.tw, wsg, Atom.sg], by
      simp [fsmul, ftTw, Atom.tw, wsg, Atom.sg, sSgn, sVec]⟩

/-- **[R.15a.3.p2.v59l]** `-k̸` against `(-k)̸`: related with the sign `1`. -/
theorem FRel.neg_mom_neg (e : Equiv.Perm ℕ) (v : Fin 4 → ℂ) (c : ℂ) :
    FRel e 1 (fsmul (-1) [(1, [Atom.vec v]), (c, [Atom.lT])])
      [(1, [Atom.vec (-v)]), (-c, [Atom.lT])] :=
  ⟨[(-1, [Atom.vec (v, true)]), (-c, [Atom.lT])],
    by simp [fsmul, ftTw, Atom.tw, wsg, Atom.sg], by
      simp [ftTw, Atom.tw, wsg, Atom.sg, sSgn, sVec]⟩

/-- **[R.15a.3.p2.v59l]** Gluon terms are related to themselves. -/
theorem gluonTermsD_refl (e : Equiv.Perm ℕ) (u : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (ht : ∀ h, u.gnum h ≠ .transverse) :
    List.Forall₂ (EntRel e) (gluonTermsD u H η h) (gluonTermsD u H η h) := by
  have hm := FRel.mom e (cvec (u.propMom h H.loops)) (ltCoeff u H.dir h)
  have hw : FRel e 1 (vtxLine u H h) (vtxLine u H h) := FRel.refl _ (by simp [vtxLine])
  have hw' : FRel e 1 (vtxLineRev u H (Γ.g.pair h)) (vtxLineRev u H (Γ.g.pair h)) :=
    FRel.refl _ (by simp [fsmul, vtxLineRev])
  have hv := FRel.vec e 1 (cvec wilsonDir)
  have h1 := ht h
  have h2 := ht (Γ.g.pair h)
  unfold gluonTermsD
  dsimp only
  rcases g1 : u.gnum h <;> rcases g2 : u.gnum (Γ.g.pair h) <;>
    first
    | exact absurd g1 h1
    | exact absurd g2 h2
    | (dsimp only; split_ifs <;>
        first
        | exact .cons ⟨1, .inl rfl, rfl, hw, hv⟩ .nil
        | exact .cons ⟨1, .inl rfl, rfl, hv, hw'⟩ .nil
        | exact .cons ⟨1, .inl rfl, rfl, rfl, rfl⟩ .nil
        | exact .cons ⟨1, .inl rfl, rfl, rfl, rfl⟩ (.cons ⟨1, .inl rfl, rfl, hm, hm⟩ .nil))

/-- **[R.15a.3.p2.v59l] Flip of the representative of a gluon line:** the gluon terms [GE.E23a] at
`pair h`, with the ends swapped, are related to those at `h`, if the line has one momentum
substitution and at most one end carries a K-gluon mark. -/
theorem gluonTermsD_pair (e : Equiv.Perm ℕ) (u : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) (hs : u.lsub (Γ.g.pair h) = u.lsub h) (ht : ∀ h, u.gnum h ≠ .transverse)
    (hk : ¬ (u.gnum h = .kGluon ∧ u.gnum (Γ.g.pair h) = .kGluon))
    (hT : Γ.g.kind (Γ.g.vtx h) ≠ .target) (hT' : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) :
    List.Forall₂ (EntRel e) (gluonTermsD u H η h)
      ((gluonTermsD u H η (Γ.g.pair h)).map swapEnds) := by
  have hm1 := FRel.mom_neg e (cvec (u.propMom h H.loops)) (ltCoeff u H.dir h)
  have hm2 : FRel e 1 (vtxLine u H h) (vtxLineRev u H h) := by
    simpa only [vtxLine, vtxLineRev, cvec_lcNeg_eq] using
      FRel.mom_neg_neg e (cvec (u.vertexMom h H.loops)) (vtxLtCoeff u H.dir h)
  have hm3 : FRel e 1 (vtxLineRev u H (Γ.g.pair h)) (vtxLine u H (Γ.g.pair h)) := by
    simpa only [vtxLine, vtxLineRev, cvec_lcNeg_eq, neg_neg] using
      FRel.neg_mom_neg e (-cvec (u.vertexMom (Γ.g.pair h) H.loops))
        (-vtxLtCoeff u H.dir (Γ.g.pair h))
  have hv := FRel.vec e 1 (cvec wilsonDir)
  have h1 := ht h
  have h2 := ht (Γ.g.pair h)
  have hnn : ∀ k : LC, lcNeg (lcNeg k) = k := fun k => by cases k; simp [lcNeg]
  unfold gluonTermsD
  simp only [Γ.g.pair_invol, isCut_pair, propMom_pair_term u h hs, sqD_pair_term u H h hs, momLine,
    ltCoeff_pair_term u H.dir h hs, cvec_lcNeg_eq, hnn]
  rcases hc : Canon.isCut Γ h with _ | _
  · have hside : Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx h) := by
      simp only [Canon.isCut, bne_iff_ne.2 hT, bne_iff_ne.2 hT', Bool.true_and] at hc
      exact (by simpa using hc : Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx (Γ.g.pair h))).symm
    simp only [hside, Bool.false_eq_true, ite_false]
    rcases g1 : u.gnum h <;> rcases g2 : u.gnum (Γ.g.pair h) <;>
      dsimp only [List.map_cons, List.map_nil, swapEnds] <;>
      first
      | exact (hk ⟨g1, g2⟩).elim
      | exact absurd g1 h1
      | exact absurd g2 h2
      | exact .cons ⟨1, .inl rfl, rfl, hm2, hv⟩ .nil
      | exact .cons ⟨1, .inl rfl, rfl, hv, hm3⟩ .nil
      | exact .cons ⟨1, .inl rfl, rfl, rfl, rfl⟩ (.cons ⟨-1, .inr rfl, rfl, hm1, hm1⟩ .nil)
  · simp only [ite_true]
    rcases g1 : u.gnum h <;> rcases g2 : u.gnum (Γ.g.pair h) <;>
      dsimp only [List.map_cons, List.map_nil, swapEnds] <;>
      first
      | exact (hk ⟨g1, g2⟩).elim
      | exact absurd g1 h1
      | exact absurd g2 h2
      | exact .cons ⟨1, .inl rfl, rfl, hm2, hv⟩ .nil
      | exact .cons ⟨1, .inl rfl, rfl, hv, hm3⟩ .nil
      | exact .cons ⟨1, .inl rfl, rfl, rfl, rfl⟩ .nil

end Flip

section Vertex

/-- **[R.15a.3.p2.v59m]** The flat line of a gluon end with the label `k`. -/
def endLine (k : ℕ) : GEnd → List (FTerm (Fin 4 → ℂ))
  | .label => [(1, [Atom.idx k])]
  | .lin ts => ts

/-- **[R.15a.3.p2.v59m]** Related ends give related flat lines. -/
theorem EndRel.line {e : Equiv.Perm ℕ} {s : ℂ} {E E' : GEnd} (h : EndRel e s E E') {k k' : ℕ}
    (hk : e k = k') : FRel e s (endLine k E) (endLine k' E') := by
  cases E <;> cases E'
  · obtain rfl : s = 1 := h
    exact ⟨[(1, [Atom.idx k])], by simp [endLine, ftTw, Atom.tw, wsg, Atom.sg],
      by simp [endLine, ftTw, Atom.tw, wsg, Atom.sg, hk]⟩
  · exact h.elim
  · exact h.elim
  · exact h

/-- **[R.15a.3.p2.v59m]** The coupling factor of [GE.E24c]. -/
noncomputable def vCoup {Γ : CutGraph nf} (k : Kin nf) (v : Fin Γ.g.nV) : ℂ :=
  match Model.SM.lineRule (V := Fin 4 → ℂ) ⟨nf, k.charge, k.gaugeParam⟩ (4 * Real.pi) 1 0
    (Γ.side v) (Γ.g.kind v) (fun _ => 0) (fun _ => 0) 0 with
  | some (.vertex _ c _, _) => Chain.sideConj (Γ.side v) c
  | _ => 0

/-- **[R.15a.3.p2.v59m]** The vertex line [GE.E24c] at a `qqg` vertex on the gluon line of `r`. -/
theorem vertexLineD_qqg {Γ : CutGraph nf} (u : Term Γ) (pm : PhotonMode) {r g : Fin Γ.g.nH}
    (x : ℂ × GEnd × GEnd) {v : Fin Γ.g.nV} {f : Fin nf} (hk : Γ.g.kind v = .qqg f)
    (hf : findField Γ v .gluon 0 = some g) (hg : r = g ∨ Γ.g.pair r = g)
    (hE : Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG) :
    vertexLineD u pm [(r, x)] v =
      fsmul (vCoup (Γ := Γ) u.kin v) (endLine r (if r = g then x.2.1 else x.2.2)) := by
  have hb : ((r == g) || (Γ.g.pair r == g)) = true := by simpa using hg
  obtain ⟨c, e1, e2⟩ := x
  simp only [vertexLineD, vCoup, hk, hf, List.find?_cons, hb, beq_iff_eq, hE, ite_false]
  split_ifs <;> cases e1 <;> cases e2 <;> rfl

/-- **[R.15a.3.p2.v59m]** The flat line of a photon vertex [GE.E24c]. -/
noncomputable def photonLine (n : ℕ) (k : Kin nf) : PhotonMode → List (FTerm (Fin 4 → ℂ))
  | .metric => [(1, [Atom.idx n])]
  | .momenta => [(1, [Atom.vec (cvec k.projectorP)])]

/-- **[R.15a.3.p2.v59m]** The vertex line [GE.E24c] at a photon vertex. -/
theorem vertexLineD_current {Γ : CutGraph nf} (u : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} {f : Fin nf}
    (hk : Γ.g.kind v = .current f) :
    vertexLineD u pm ch v = fsmul (vCoup (Γ := Γ) u.kin v) (photonLine Γ.g.nH u.kin pm) := by
  simp only [vertexLineD, vCoup, hk]
  cases pm <;> rfl

/-- **[R.15a.3.p2.v59m]** Scalar multiples of related flat lines. -/
theorem FRel.smul' {e : Equiv.Perm ℕ} {s : ℂ} {a a' : List (FTerm (Fin 4 → ℂ))}
    (h : FRel e s a a') (c : ℂ) : FRel e s (fsmul c a) (fsmul c a') := by
  have := h.smul c 1
  rwa [one_mul, one_mul] at this

/-- **[R.15a.3.p2.v59n]** The sign of a vertex: `s` on the gluon line, `1` elsewhere. -/
def vSg (s : ℂ) (v : Fin Γ.g.nV) : ℂ := if (findField Γ v .gluon 0).isSome then s else 1

/-- **[R.15a.3.p2.v59n]** The choice entry of the relabelled graph for the representative `r'`:
the related entry `y` at `σH r`, or `y` with its ends swapped at `σH (pair r)`. -/
def Oriented (σH : Equiv.Perm (Fin Γ.g.nH)) (r r' : Fin Γ.g.nH) (y z : ℂ × GEnd × GEnd) : Prop :=
  (r' = σH r ∧ z = y) ∨ (r' = σH (Γ.g.pair r) ∧ z = swapEnds y)

/-- **[R.15a.3.p2.v59n] The vertex line [GE.E24c] transports**, whichever end of the gluon line is
the representative. -/
theorem vertexLineD_rel (t : Term (Γ.relabel σV σH)) (pm : PhotonMode) {r r' : Fin Γ.g.nH}
    {x y z : ℂ × GEnd × GEnd} {e : Equiv.Perm ℕ} {s : ℂ} (h1 : EndRel e s x.2.1 y.2.1)
    (h2 : EndRel e s x.2.2 y.2.2) (hz : Oriented σH r r' y z) (he : e r = r')
    (he0 : e Γ.g.nH = Γ.g.nH) (hr : Γ.g.pair r ≠ r) {v : Fin Γ.g.nV}
    (hff : findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : (∃ f, Γ.g.kind v = .current f ∧ findField Γ v .gluon 0 = none) ∨
      ∃ f g, Γ.g.kind v = .qqg f ∧ findField Γ v .gluon 0 = some g ∧ (r = g ∨ Γ.g.pair r = g) ∧
        Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG) :
    FRel e (vSg s v) (vertexLineD t.unrelabel pm [(r, x)] v)
      (vertexLineD (Γ := Γ.relabel σV σH) t pm [(r', z)] (σV v)) := by
  have hc : vCoup (Γ := Γ.relabel σV σH) t.kin (σV v) = vCoup (Γ := Γ) t.unrelabel.kin v := by
    simp only [vCoup, relabel_kind, relabel_side]
    rfl
  rcases hv with ⟨f, hk, hn⟩ | ⟨f, g, hk, hg, hrg, hE⟩
  · rw [vertexLineD_current _ pm _ hk,
      vertexLineD_current (Γ := Γ.relabel σV σH) t pm _ ((relabel_kind Γ σV σH v).trans hk), hc]
    simp only [vSg, hn, Option.isSome_none, Bool.false_eq_true, ite_false]
    refine FRel.smul' (FRel.refl _ ?_) _
    cases pm
    · intro t ht k hk'
      simp only [photonLine, List.mem_singleton] at ht
      subst ht
      simp only [List.mem_singleton, Atom.idx.injEq] at hk'
      rw [hk', he0]
    · simp [photonLine]
  · have hrg' : r' = σH g ∨ (Γ.relabel σV σH).g.pair r' = σH g := by
      rcases hz with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> rcases hrg with rfl | rfl
      · exact .inl rfl
      · exact .inr (relabel_pair Γ σV σH _)
      · exact .inr ((relabel_pair Γ σV σH _).trans (congrArg σH (Γ.g.pair_invol _)))
      · exact .inl rfl
    have hE' : (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx
        ((Γ.relabel σV σH).g.pair (σH g))) ≠ .eikonalG := by
      rw [relabel_pair, relabel_vtx, relabel_kind]; exact hE
    rw [vertexLineD_qqg _ pm _ hk hg hrg hE,
      vertexLineD_qqg (Γ := Γ.relabel σV σH) t pm z ((relabel_kind Γ σV σH v).trans hk)
        (hff.trans (congrArg (Option.map σH) hg)) hrg' hE', hc]
    simp only [vSg, hg, Option.isSome_some, ite_true]
    refine FRel.smul' (EndRel.line ?_ he) _
    rcases hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hrg with rfl | rfl
    · exact (congrArg₂ (EndRel e s) (ite_eq_left rfl) (ite_eq_left rfl)).mpr h1
    · exact (congrArg₂ (EndRel e s) (ite_eq_right hr.symm)
        (ite_eq_right fun h => hr (σH.injective h).symm)).mpr h2
    · exact (congrArg₂ (EndRel e s) (ite_eq_left rfl)
        (ite_eq_right fun h => hr (σH.injective h))).mpr h1
    · exact (congrArg₂ (EndRel e s) (ite_eq_right hr.symm) (ite_eq_left rfl)).mpr h2

end Vertex

section Chain

/-- **[R.15a.3.p2.v59o]** Factor lists related factor by factor, with the list of signs. -/
inductive ERel (e : Equiv.Perm ℕ) : List ℂ → List (List (FTerm (Fin 4 → ℂ))) →
    List (List (FTerm (Fin 4 → ℂ))) → Prop
  | nil : ERel e [] [] []
  | cons {s S a a' A A'} : FRel e s a a' → ERel e S A A' → ERel e (s :: S) (a :: A) (a' :: A')

/-- **[R.15a.3.p2.v59o]** Concatenation of related factor lists. -/
theorem ERel.append {e : Equiv.Perm ℕ} {S S' A A' B B'} (h : ERel e S A A') (h' : ERel e S' B B') :
    ERel e (S ++ S') (A ++ B) (A' ++ B') := by
  induction h with
  | nil => exact h'
  | cons ha _ ih => exact .cons ha ih

/-- **[R.15a.3.p2.v59o]** Dropping factors. -/
theorem ERel.drop {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') (n : ℕ) :
    ERel e (S.drop n) (A.drop n) (A'.drop n) := by
  induction h generalizing n with
  | nil => simpa using ERel.nil
  | cons ha h ih => cases n with
    | zero => exact .cons ha h
    | succ n => exact ih n

/-- **[R.15a.3.p2.v59o]** Keeping the first factors. -/
theorem ERel.take {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') (n : ℕ) :
    ERel e (S.take n) (A.take n) (A'.take n) := by
  induction h generalizing n with
  | nil => simpa using ERel.nil
  | cons ha h ih => cases n with
    | zero => exact .nil
    | succ n => exact .cons ha (ih n)

/-- **[R.15a.3.p2.v59o]** Related factor lists have one length. -/
theorem ERel.length {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') :
    A.length = S.length ∧ A'.length = S.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons _ _ ih => simp [ih.1, ih.2]

/-- **[R.15a.3.p2.v59o]** Dropping the last factor. -/
theorem ERel.dropLast {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') :
    ERel e S.dropLast A.dropLast A'.dropLast := by
  rw [List.dropLast_eq_take, List.dropLast_eq_take, List.dropLast_eq_take, h.length.1, h.length.2]
  exact h.take _

/-- **[R.15a.3.p2.v59o]** The product of related factors is related with the product of signs. -/
theorem ERel.foldr {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') :
    FRel e S.prod (A.foldr fmul fone) (A'.foldr fmul fone) := by
  induction h with
  | nil => exact FRel.refl _ (by simp [fone])
  | cons ha _ ih => rw [List.prod_cons]; exact ha.mul ih

/-- **[R.15a.3.p2.v59o]** A quark line [GE.E22] has no Lorentz label. -/
theorem quarkLineD_noIdx {Γ : CutGraph nf} (u : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (h : Fin Γ.g.nH) : ∀ t ∈ quarkLineD u H η h, ∀ k, Atom.idx k ∉ t.2 := by
  have hmul : ∀ a b : List (FTerm (Fin 4 → ℂ)), (∀ t ∈ a, ∀ k, Atom.idx k ∉ t.2) →
      (∀ t ∈ b, ∀ k, Atom.idx k ∉ t.2) → ∀ t ∈ fmul a b, ∀ k, Atom.idx k ∉ t.2 := by
    intro a b ha hb t ht k
    simp only [fmul, List.mem_flatMap, List.mem_map] at ht
    obtain ⟨x, hx, y, hy, rfl⟩ := ht
    simp [ha x hx k, hb y hy k]
  have hsm : ∀ (c : ℂ) (a : List (FTerm (Fin 4 → ℂ))), (∀ t ∈ a, ∀ k, Atom.idx k ∉ t.2) →
      ∀ t ∈ fsmul c a, ∀ k, Atom.idx k ∉ t.2 := by
    intro c a ha t ht k
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ht
    exact ha x hx k
  have hone : ∀ t ∈ (fone : List (FTerm (Fin 4 → ℂ))), ∀ k, Atom.idx k ∉ t.2 := by simp [fone]
  have hmat : ∀ M, ∀ t ∈ matLine M, ∀ k, Atom.idx k ∉ t.2 := by
    intro M t ht k
    unfold matLine at ht
    split_ifs at ht
    · exact hone t ht k
    · obtain ⟨I, rfl⟩ := (List.mem_ofFn' _ _).1 ht
      simp
  have hmom : ∀ g v, ∀ t ∈ momLine u H g v, ∀ k, Atom.idx k ∉ t.2 := by simp [momLine]
  unfold quarkLineD
  dsimp only
  refine hmul _ _ (hmat _) (hmul _ _ ?_ (hmat _))
  split_ifs <;> (try split) <;> first
    | exact hone
    | exact hsm _ _ hone
    | exact hsm _ _ (hmom _ _)
    | exact hmom _ _

/-- **[R.15a.3.p2.v59p]** The signs of the chain factors [GE.E24f] along `hs`. -/
def chainSg (s : ℂ) : List (Fin Γ.g.nH) → List ℂ
  | [] => []
  | _ :: rest => (rest.reverse.flatMap fun ho => [1, vSg s (Γ.g.vtx ho)]) ++ [1]

/-- **[R.15a.3.p2.v59p] The chain factors [GE.E24f] transport**, whichever end of the gluon line is
the representative: factor by factor with the signs [R.15a.3.p2.v59p]. -/
theorem chainElemsD_rel (t : Term (Γ.relabel σV σH)) (hres : ∀ h, t.res h = none)
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (pm : PhotonMode) {r r' : Fin Γ.g.nH}
    {x y z : ℂ × GEnd × GEnd} {e : Equiv.Perm ℕ} {s : ℂ} (h1 : EndRel e s x.2.1 y.2.1)
    (h2 : EndRel e s x.2.2 y.2.2) (hz : Oriented σH r r' y z) (he : e r = r')
    (he0 : e Γ.g.nH = Γ.g.nH) (hr : Γ.g.pair r ≠ r) (hs : List (Fin Γ.g.nH))
    (hff : ∀ v, findField (Γ.relabel σV σH) (σV v) .gluon 0 = (findField Γ v .gluon 0).map σH)
    (hv : ∀ ho ∈ hs.tail,
      (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f ∧ findField Γ (Γ.g.vtx ho) .gluon 0 = none) ∨
      ∃ f g, Γ.g.kind (Γ.g.vtx ho) = .qqg f ∧ findField Γ (Γ.g.vtx ho) .gluon 0 = some g ∧
        (r = g ∨ Γ.g.pair r = g) ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair g)) ≠ .eikonalG) :
    ERel e (chainSg s hs) (chainElemsD t.unrelabel H.unrelabel η pm hs [(r, x)])
      (chainElemsD (Γ := Γ.relabel σV σH) t H η pm (hs.map σH) [(r', z)]) := by
  have hq : ∀ h, FRel e 1 (quarkLineD t.unrelabel H.unrelabel η h)
      (quarkLineD (Γ := Γ.relabel σV σH) t H η (σH h)) := fun h => by
    rw [quarkLineD_unrelabel_term t hres]
    exact FRel.refl _ fun a ha k hk => absurd hk (quarkLineD_noIdx _ _ _ _ a ha k)
  cases hs with
  | nil => exact .nil
  | cons h0 rest =>
    have key : ∀ l : List (Fin Γ.g.nH), (∀ ho ∈ l, ho ∈ rest) →
        ERel e (l.flatMap fun ho => [1, vSg s (Γ.g.vtx ho)])
          (l.flatMap fun ho => [quarkLineD t.unrelabel H.unrelabel η ho,
            vertexLineD t.unrelabel pm [(r, x)] (Γ.g.vtx ho) ++
              ctVertexLineD t.unrelabel H.unrelabel pm ho])
          ((l.map σH).flatMap fun ho => [quarkLineD (Γ := Γ.relabel σV σH) t H η ho,
            vertexLineD (Γ := Γ.relabel σV σH) t pm [(r', z)] ((Γ.relabel σV σH).g.vtx ho) ++
              ctVertexLineD (Γ := Γ.relabel σV σH) t H pm ho]) := by
      intro l
      induction l with
      | nil => intro _; exact .nil
      | cons a l ih =>
        intro hl
        have ha := hv a (hl a List.mem_cons_self)
        have hct : ctVertexLineD t.unrelabel H.unrelabel pm a = [] := by
          rcases ha with ⟨f, hk, -⟩ | ⟨f, g, hk, -⟩ <;> simp [ctVertexLineD, hk]
        have hct' : ctVertexLineD (Γ := Γ.relabel σV σH) t H pm (σH a) = [] := by
          rcases ha with ⟨f, hk, -⟩ | ⟨f, g, hk, -⟩ <;>
            simp only [ctVertexLineD, relabel_vtx, relabel_kind, hk]
        have hve := vertexLineD_rel t pm h1 h2 hz he he0 hr (hff _) ha
        refine .cons (hq a) (.cons ?_ (ih fun b hb => hl b (List.mem_cons_of_mem _ hb)))
        rw [hct, hct', List.append_nil, List.append_nil, relabel_vtx]
        exact hve
    have hk := key rest.reverse fun a ha => List.mem_reverse.1 ha
    rw [List.map_reverse] at hk
    exact hk.append (.cons (hq h0) .nil)

end Chain

end DISFact.GE
