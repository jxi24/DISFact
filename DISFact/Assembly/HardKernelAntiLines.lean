import DISFact.Assembly.HardKernelAntiShape
import DISFact.Assembly.HardKernelAntiPipe
import DISFact.Assembly.HardKernelVertex
import DISFact.Assembly.HardKernelCtRelabel

/-!
# Lines and vertices of the reversed chain (P4.h13.l)

On the reversed graph an uncut quark line has the opposite momentum, a cut line the same positive-energy momentum, a `ctQuark` vertex the
opposite momentum, and the other vertices are unchanged. The numerators [G.37.E28] agree if the words do, up to the reversal of [P4.h13.h].
-/

namespace DISFact.GE

open Complex _root_.DISFact.PartonicEval _root_.DISFact.HardKernelReal _root_.DISFact.HardKernelAnti

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.l1a]** A split of the loop momenta, read on the reversed graph. -/
def revSplit (H : HardSplit Γ) : HardSplit Γ.rev := ⟨H.dir, H.loops, H.lsq, H.extra⟩

section lines

variable (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)

/-- **[P4.h13.l1a]** The line momenta of the reversed routing. -/
theorem propMom_rev (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base k (revRouting R)).propMom h L = (Term.base k R).propMom h L := rfl

/-- **[P4.h13.l1a]** The two half-edges of a line have opposite momenta. -/
theorem propMom_pair (h : Fin Γ.g.nH) (L : FullLoop Γ) :
    (Term.base k R).propMom (Γ.g.pair h) L = lcNeg ((Term.base k R).propMom h L) :=
  ((Term.base k R).vertexMom_eq_propMom (Γ.g.pair h) rfl L).symm.trans ((Term.base k R).vertexMom_rev_eq h rfl L)

/-- **[P4.h13.l1a]** The complex vector of the opposite momentum. -/
theorem cvec_lcNeg (v : LC) : cvec (lcNeg v) = (-1 : ℂ) • cvec v := by
  funext μ
  fin_cases μ <;> simp [cvec, lcNeg, LC.toMink] <;> ring

/-- **[P4.h13.l1a]** The square of the opposite momentum. -/
theorem dot_lcNeg (v : LC) : LC.dot (lcNeg v) (lcNeg v) = LC.dot v v := by
  simp [LC.dot, lcNeg]

/-- **[P4.h13.l1b]** A cut quark line whose outgoing half-edge is right of the cut. -/
theorem lead_cut_right (t : Term Γ) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    {H : HardSplit Γ} (hH : H.dir = 0) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hs : Γ.side (Γ.g.vtx ho) = false) :
    Lead (quarkLineD t H η ho) 1 [.vec (cvec (t.propMom (Γ.g.pair ho) H.loops))] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    ((lead_momLine t hH (Γ.g.pair ho) (t.propMom (Γ.g.pair ho) H.loops)).fmul (Lead.single 1 [])))
  simp only [mul_one, List.append_nil, List.nil_append] at h
  simpa only [quarkLineD, hT, hc, hs, hres, Bool.false_eq_true, ite_false, ite_true, hins, matLine_one, fone] using h

/-- **[P4.h13.l1c]** The sign of the momentum of a line on the reversed graph. -/
noncomputable def lineSign (Γ : CutGraph nf) (h : Fin Γ.g.nH) : ℂ := if Canon.isCut Γ h then 1 else -1

/-- **[P4.h13.l1c]** A line is cut in both of its orientations. -/
theorem isCut_pair_eq (h : Fin Γ.g.nH) : Canon.isCut Γ (Γ.g.pair h) = Canon.isCut Γ h := by
  unfold Canon.isCut
  rw [Γ.g.pair_invol]
  cases (Γ.g.kind (Γ.g.vtx h) != .target) <;> cases (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) != .target) <;>
    cases Γ.side (Γ.g.vtx h) <;> cases Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> rfl

/-- **[P4.h13.l2] An inner quark line** of the graph and of the reversed graph. -/
theorem line_rev (hH : H.dir = 0) (η : ℝ) {h : Fin Γ.g.nH} (h1 : Γ.g.kind (Γ.g.vtx h) ≠ .target)
    (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) : ∃ (c : ℂ) (x : Fin 4 → ℂ),
      Lead (quarkLineD (Term.base k R) H η h) c [.vec x] ∧
      Lead (quarkLineD (Term.base k (revRouting R)) (revSplit H) η (Γ.g.pair h)) c [.vec (lineSign Γ h • x)] := by
  have hT : (Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) = false := by simp [h1, h2]
  have hT' : (Γ.rev.g.kind (Γ.rev.g.vtx (Γ.g.pair h)) == .target ||
      Γ.rev.g.kind (Γ.rev.g.vtx (Γ.rev.g.pair (Γ.g.pair h))) == .target) = false := by
    change (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h))) == .target) = false
    rw [Γ.g.pair_invol]; simp [h1, h2]
  by_cases hc : Canon.isCut Γ h = true
  · have hc' : Canon.isCut Γ.rev (Γ.g.pair h) = true := (isCut_pair_eq h).trans hc
    have hs1 : Γ.side (Γ.g.vtx h) ≠ Γ.side (Γ.g.vtx (Γ.g.pair h)) := by
      simp only [Canon.isCut, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc; exact hc.2
    have e : lineSign Γ h = 1 := ite_eq_left hc
    rw [e]
    cases hs : Γ.side (Γ.g.vtx h)
    · refine ⟨1, _, lead_cut_right (Term.base k R) (fun _ => rfl) (fun _ => rfl) hH η hT hc hs, ?_⟩
      have hs' : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair h)) = true := by
        change Γ.side (Γ.g.vtx (Γ.g.pair h)) = true
        cases h3 : Γ.side (Γ.g.vtx (Γ.g.pair h)); exacts [absurd (hs.trans h3.symm) hs1, rfl]
      have L := lead_cut (Term.base k (revRouting R)) (fun _ => rfl) (fun _ => rfl) (H := revSplit H) hH η hT' hc' hs'
      rw [one_smul]; exact L
    · refine ⟨1, _, lead_cut (Term.base k R) (fun _ => rfl) (fun _ => rfl) hH η hT hc hs, ?_⟩
      have hs' : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair h)) = false := by
        change Γ.side (Γ.g.vtx (Γ.g.pair h)) = false
        cases h3 : Γ.side (Γ.g.vtx (Γ.g.pair h)); exacts [rfl, absurd (hs.trans h3.symm) hs1]
      have L := lead_cut_right (Term.base k (revRouting R)) (fun _ => rfl) (fun _ => rfl) (H := revSplit H) hH η hT' hc' hs'
      have hp : Γ.rev.g.pair (Γ.g.pair h) = h := Γ.g.pair_invol h
      rw [hp] at L
      rw [one_smul]; exact L
  · have hc0 : Canon.isCut Γ h = false := by simpa using hc
    have hc' : Canon.isCut Γ.rev (Γ.g.pair h) = false := (isCut_pair_eq h).trans hc0
    have hs1 : Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx h) := by
      simp only [Canon.isCut, h1, h2, Bool.and_eq_false_iff, bne_eq_false_iff_eq, false_or] at hc0; exact hc0.symm
    have e : lineSign Γ h = -1 := ite_eq_right hc
    refine ⟨_, _, lead_prop (Term.base k R) (fun _ => rfl) (fun _ => rfl) hH η hT hc0, ?_⟩
    have L := lead_prop (Term.base k (revRouting R)) (fun _ => rfl) (fun _ => rfl) (H := revSplit H) hH η hT' hc'
    have hp : (Term.base k (revRouting R)).propMom (Γ.g.pair h) (revSplit H).loops = lcNeg ((Term.base k R).propMom h H.loops) :=
      propMom_pair k R h H.loops
    have hs2 : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx h) := hs1
    rw [hp, hs2, dot_lcNeg, cvec_lcNeg] at L
    rw [e]; exact L

/-- **[P4.h13.l3]** The atom of a current or quark–gluon vertex: the photon label, or the label `r` of the gluon. -/
def slotAtom (Γ : CutGraph nf) (r : Fin Γ.g.nH) (v : Fin Γ.g.nV) : Chain.Atom (Fin 4 → ℂ) :=
  if code (Γ.g.kind v) = 0 then .idx (r : ℕ) else .idx Γ.g.nH

/-- **[P4.h13.l4] A current or quark–gluon vertex** of the graph and of the reversed graph. `o` starts a quark line there, `p'` ends one. -/
theorem slot_rev (hD : Γ.IsDIS) {r : Fin Γ.g.nH} (c : ℂ) {o p' : Fin Γ.g.nH} (hv : Γ.g.vtx p' = Γ.g.vtx o)
    (hk : (∃ g, Γ.g.kind (Γ.g.vtx o) = .current g) ∨ (∃ g, Γ.g.kind (Γ.g.vtx o) = .qqg g) ∧ ∃ hg,
      findField Γ (Γ.g.vtx o) .gluon 0 = some hg ∧ (r == hg || Γ.g.pair r == hg) = true) : ∃ e : ℂ,
      Lead (vertexLineD (Term.base k R) .metric [(r, (c, .label, .label))] (Γ.g.vtx o) ++ ctVertexLineD (Term.base k R) H .metric o)
        e [slotAtom Γ r (Γ.g.vtx o)] ∧
      Lead (vertexLineD (Term.base k (revRouting R)) .metric [(r, (c, .label, .label))] (Γ.rev.g.vtx p') ++
        ctVertexLineD (Term.base k (revRouting R)) (revSplit H) .metric p') e [slotAtom Γ r (Γ.g.vtx o)] := by
  have hv' : Γ.rev.g.vtx p' = Γ.g.vtx o := hv
  rcases hk with ⟨g, hk⟩ | ⟨⟨g, hk⟩, hg, hf, hr⟩
  · have ha : slotAtom Γ r (Γ.g.vtx o) = .idx Γ.g.nH := by simp [slotAtom, hk, code]
    rw [ha]
    have L := lead_current (Term.base k R) H [(r, (c, .label, .label))] hk
    have L' := lead_current (Term.base k (revRouting R)) (revSplit H) [(r, (c, .label, .label))] (ho := p') (f := g)
      (by change Γ.g.kind (Γ.g.vtx p') = _; rw [hv]; exact hk)
    have hs : Γ.rev.side (Γ.rev.g.vtx p') = Γ.side (Γ.g.vtx o) := congrArg Γ.side hv
    rw [hs] at L'
    exact ⟨_, L, L'⟩
  · have ha : slotAtom Γ r (Γ.g.vtx o) = .idx (r : ℕ) := by simp [slotAtom, hk, code]
    rw [ha]
    have L := lead_qqg (Term.base k R) H c hk hf hr (hD.no_eikonal _)
    have L' := lead_qqg (Term.base k (revRouting R)) (revSplit H) (ho := p') (hg := hg) (r := r) (f := g) c
      (by change Γ.g.kind (Γ.g.vtx p') = _; rw [hv]; exact hk)
      (by rw [hv']; exact (findField_rev (Γ := Γ) _ _ 0).trans hf) hr (hD.no_eikonal _)
    have hs : Γ.rev.side (Γ.rev.g.vtx p') = Γ.side (Γ.g.vtx o) := congrArg Γ.side hv
    rw [hs] at L'
    exact ⟨_, L, L'⟩

/-- **[P4.h13.l5] A current or its counterterm**, in a chain without gluons. -/
theorem photon_rev {o p' : Fin Γ.g.nH} (hv : Γ.g.vtx p' = Γ.g.vtx o) (ρ : Fin Γ.g.nH → Option (LineRes Γ))
    (ρ' : Fin Γ.rev.g.nH → Option (LineRes Γ.rev))
    (hk : (∃ g, Γ.g.kind (Γ.g.vtx o) = .current g) ∨ ∃ g j, Γ.g.kind (Γ.g.vtx o) = .ctCurrent g j) : ∃ e : ℂ,
      Lead (vertexLineD ((Term.base k R).withRes ρ) .metric [] (Γ.g.vtx o) ++ ctVertexLineD ((Term.base k R).withRes ρ) H .metric o)
        e [.idx Γ.g.nH] ∧
      Lead (vertexLineD ((Term.base k (revRouting R)).withRes ρ') .metric [] (Γ.rev.g.vtx p') ++
        ctVertexLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) .metric p') e [.idx Γ.g.nH] := by
  have hs : Γ.rev.side (Γ.rev.g.vtx p') = Γ.side (Γ.g.vtx o) := congrArg Γ.side hv
  have hk' : Γ.rev.g.kind (Γ.rev.g.vtx p') = Γ.g.kind (Γ.g.vtx o) := congrArg Γ.g.kind hv
  rcases hk with ⟨g, hk⟩ | ⟨g, j, hk⟩
  · have L := lead_current ((Term.base k R).withRes ρ) H [] hk
    have L' := lead_current ((Term.base k (revRouting R)).withRes ρ') (revSplit H) [] (hk'.trans hk)
    rw [hs] at L'
    exact ⟨_, L, L'⟩
  · have key : ∀ {Δ : CutGraph nf} (t : Term Δ) (H : HardSplit Δ) (o : Fin Δ.g.nH), Δ.g.kind (Δ.g.vtx o) = .ctCurrent g j →
        vertexLineD t .metric [] (Δ.g.vtx o) ++ ctVertexLineD t H .metric o =
          [(Chain.sideConj (Δ.side (Δ.g.vtx o)) (I * 1 * (t.kin.charge g : ℂ)), [.idx Δ.g.nH])] := by
      intro Δ t H o h
      have h1 : vertexLineD t .metric [] (Δ.g.vtx o) = [] := by
        unfold vertexLineD
        simp only [h, List.find?_nil]
        cases findField Δ (Δ.g.vtx o) .gluon 0 <;> rfl
      rw [h1, List.nil_append]
      simp only [ctVertexLineD, h, fsmul, List.map_cons, List.map_nil, mul_one]
    refine ⟨_, by rw [key _ _ _ hk]; exact Lead.single _ _, ?_⟩
    rw [key _ _ _ (hk'.trans hk), hs]
    exact Lead.single _ _

/-- **[P4.h13.l6]** Conservation at a vertex with two half-edges and no photon: the momentum passes through. -/
theorem propMom_through (hD : Γ.IsDIS) {o p : Fin Γ.g.nH} (hv : Γ.g.vtx (Γ.g.pair p) = Γ.g.vtx o) (hne : Γ.g.pair p ≠ o) {g : Fin nf} {j : ℕ}
    (hk : Γ.g.kind (Γ.g.vtx o) = .ctQuark g j) (L : FullLoop Γ) : (Term.base k R).propMom p L = (Term.base k R).propMom o L := by
  have hs := fields_eq_signature hD (v := Γ.g.vtx o) (s := {.quark g, .antiquark g}) (by rw [hk]; rfl)
  have hcard : (Γ.g.halfEdgesAt (Γ.g.vtx o)).card = 2 := by
    have := congrArg Multiset.card hs
    simpa using this
  have he : ({o, Γ.g.pair p} : Finset (Fin Γ.g.nH)) = Γ.g.halfEdgesAt (Γ.g.vtx o) := by
    refine Finset.eq_of_subset_of_card_le ?_ (by rw [hcard, Finset.card_pair hne.symm])
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · simp [FGraph.halfEdgesAt]
    · rw [Finset.mem_singleton.1 hx]; simp [FGraph.halfEdgesAt, hv]
  have c1 := R.cons_loop (Γ.g.vtx o)
  have c2 := R.cons_q (Γ.g.vtx o)
  have hq : qSource Γ (Γ.g.vtx o) = 0 := by unfold qSource; rw [hk]; rfl
  rw [← he, Finset.sum_pair hne.symm, R.pair_loop] at c1
  rw [← he, Finset.sum_pair hne.symm, R.pair_q, hq] at c2
  have d1 : R.loopCoeff p = R.loopCoeff o := (sub_eq_zero.1 (by rw [sub_eq_add_neg]; exact c1)).symm
  have d2 : R.qCoeff p = R.qCoeff o := by linarith
  simp only [Term.propMom, Term.base, MomSub.id_apply, lineMomentum, d1, d2]

/-- **[P4.h13.l7] A `ctQuark` vertex** of the graph and of the reversed graph. -/
theorem ctQuark_rev (hD : Γ.IsDIS) (hH : H.dir = 0) {o p : Fin Γ.g.nH} (hv : Γ.g.vtx (Γ.g.pair p) = Γ.g.vtx o) (hne : Γ.g.pair p ≠ o)
    (ρ : Fin Γ.g.nH → Option (LineRes Γ)) (ρ' : Fin Γ.rev.g.nH → Option (LineRes Γ.rev)) {g : Fin nf} {j : ℕ}
    (hk : Γ.g.kind (Γ.g.vtx o) = .ctQuark g j) : ∃ (e : ℂ) (x : Fin 4 → ℂ),
      Lead (vertexLineD ((Term.base k R).withRes ρ) .metric [] (Γ.g.vtx o) ++ ctVertexLineD ((Term.base k R).withRes ρ) H .metric o)
        e [.vec x] ∧
      Lead (vertexLineD ((Term.base k (revRouting R)).withRes ρ') .metric [] (Γ.rev.g.vtx (Γ.g.pair p)) ++
        ctVertexLineD ((Term.base k (revRouting R)).withRes ρ') (revSplit H) .metric (Γ.g.pair p)) e [.vec ((-1 : ℂ) • x)] := by
  have hs : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair p)) = Γ.side (Γ.g.vtx o) := congrArg Γ.side hv
  have hk' : Γ.rev.g.kind (Γ.rev.g.vtx (Γ.g.pair p)) = Γ.g.kind (Γ.g.vtx o) := congrArg Γ.g.kind hv
  have key : ∀ {Δ : CutGraph nf} (t : Term Δ) {H : HardSplit Δ} (_ : H.dir = 0) (o : Fin Δ.g.nH), Δ.g.kind (Δ.g.vtx o) = .ctQuark g j →
      Lead (vertexLineD t .metric [] (Δ.g.vtx o) ++ ctVertexLineD t H .metric o)
        (Chain.sideConj (Δ.side (Δ.g.vtx o)) I * 1) [.vec (cvec (t.vertexMom o H.loops))] := by
    intro Δ t H hH o h
    have h1 : vertexLineD t .metric [] (Δ.g.vtx o) = [] := by
      unfold vertexLineD
      simp only [h, List.find?_nil]
      cases findField Δ (Δ.g.vtx o) .gluon 0 <;> rfl
    rw [h1, List.nil_append]
    simp only [ctVertexLineD, h]
    exact (lead_momLine t hH o _).fsmul _
  have L := key ((Term.base k R).withRes ρ) hH o hk
  have L' := key ((Term.base k (revRouting R)).withRes ρ') (H := revSplit H) hH (Γ.g.pair p) (hk'.trans hk)
  have e1 : ((Term.base k R).withRes ρ).vertexMom o H.loops = (Term.base k R).propMom o H.loops := rfl
  have e2 : ((Term.base k (revRouting R)).withRes ρ').vertexMom (Γ.g.pair p) (revSplit H).loops =
      (Term.base k R).propMom (Γ.g.pair p) H.loops := rfl
  rw [e1] at L
  rw [e2, propMom_pair, propMom_through k R hD hv hne hk, hs, cvec_lcNeg] at L'
  exact ⟨_, _, L, L'⟩

/-- **[P4.h13.l8]** The gluon line has the same leading term on the two graphs. -/
theorem gluonTerms_rev (hG : k.gaugeParam = 1) (η : ℝ) (r : Fin Γ.g.nH) : ∃ (c : ℂ) (u u' : List (ℂ × GEnd × GEnd)),
    gluonTermsD (Term.base k R) H η r = (c, .label, .label) :: u ∧
    gluonTermsD (Term.base k (revRouting R)) (revSplit H) η r = (c, .label, .label) :: u' ∧ (∀ x ∈ u, x.1 = 0) ∧ ∀ x ∈ u', x.1 = 0 := by
  by_cases hc : Canon.isCut Γ r = true
  · exact ⟨-1, [], [], gluonTermsD_cut _ H η hc fun _ => rfl, gluonTermsD_cut (Γ := Γ.rev) _ (revSplit H) η hc fun _ => rfl, by simp, by simp⟩
  · have hc' : Canon.isCut Γ r = false := by simpa using hc
    obtain ⟨e1, e2, h1⟩ := gluonTermsD_uncut (Term.base k R) H η hc' (fun _ => rfl) hG
    obtain ⟨e1', e2', h2⟩ := gluonTermsD_uncut (Γ := Γ.rev) (Term.base k (revRouting R)) (revSplit H) η hc' (fun _ => rfl) hG
    exact ⟨_, _, _, h1, h2, by simp, by simp⟩

end lines

/-! ### The numerator from its leading word -/

/-- **[P4.h13.l9]** All terms of the numerator [G.37.E28]. -/
noncomputable def numTerms (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs : List (Fin Γ.g.nH)) : List (Chain.FTerm (Fin 4 → ℂ)) :=
  ((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap (chainLineD t H η .metric hs)

/-- **[P4.h13.l9]** The terms without gluon lines. -/
theorem numTerms_nil (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs : List (Fin Γ.g.nH)) (hg : gluonReps (Γ := Γ) = []) :
    numTerms t H η hs = chainLineD t H η .metric hs [] := by
  simp only [numTerms, hg, List.map_nil, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- **[P4.h13.l9]** The leading word of the terms with one gluon line. -/
theorem lead_numTerms (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (hs : List (Fin Γ.g.nH)) {r : Fin Γ.g.nH} (hg : gluonReps (Γ := Γ) = [r])
    {c : ℂ} {u : List (ℂ × GEnd × GEnd)} (hr : gluonTermsD t H η r = (c, .label, .label) :: u) (hu : ∀ x ∈ u, x.1 = 0) {C : ℂ}
    {w : List (Chain.Atom (Fin 4 → ℂ))} (hL : Lead (chainLineD t H η .metric hs [(r, (c, .label, .label))]) C w) :
    Lead (numTerms t H η hs) C w := by
  have e : numTerms t H η hs = chainLineD t H η .metric hs [(r, (c, .label, .label))] ++
      u.flatMap fun x => chainLineD t H η .metric hs [(r, x)] := by
    simp only [numTerms, hg, List.map_cons, List.map_nil, hr, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.flatMap_map]
  rw [e]
  refine lead_append_zero hL fun y hy => ?_
  obtain ⟨x, hx, hy⟩ := List.mem_flatMap.1 hy
  obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
  simp [hu x hx]

/-- **[P4.h13.l9]** The numerator [G.37.E28] from its leading word. -/
theorem numerator_of_lead (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) {a b : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hoc : openChain t = some (a :: hs)) (hb : Γ.g.pair ((a :: hs).getLast (by simp)) = b) {C : ℂ} {w : List (Chain.Atom (Fin 4 → ℂ))}
    (hL : Lead (numTerms t H η (a :: hs)) C w) :
    quarkDISNumerator t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * quarkContraction t a b
          ((-(photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).1) • flatMatD H d [(C, w)] +
            (photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).2 • flatMatD H d [(C, w.map (photonSub Γ.g.nH))]) := by
  rw [← hL.flatMatD H d, ← (hL.map (List.map (photonSub Γ.g.nH))).flatMatD H d, ← hb]
  unfold quarkDISNumerator
  rw [hoc]
  rfl

/-- **[P4.h13.l10] The numerators [G.37.E28] agree** if the words have equal traces. -/
theorem numerator_rev_of_words (hK : QuarkLineKinds Γ) (t : Term Γ) (t' : Term Γ.rev) (hkin : t'.kin = t.kin) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) {a b : Fin Γ.g.nH} {hs hs' : List (Fin Γ.g.nH)} {f : Fin nf}
    (hoc : openChain t = some (a :: hs)) (hoc' : openChain t' = some (b :: hs'))
    (hb : Γ.g.pair ((a :: hs).getLast (by simp)) = b) (ha : Γ.g.pair ((b :: hs').getLast (by simp)) = a)
    (hTa : Γ.g.kind (Γ.g.vtx a) = .target) (hTb : Γ.g.kind (Γ.g.vtx b) = .target) (hfa : Γ.g.field a = .quark f)
    (hfb : Γ.g.field b = .antiquark f) (hc : closedFermionLoops (Γ := Γ) = 0) (hc' : closedFermionLoops (Γ := Γ.rev) = 0) {C C' : ℂ}
    {w w' : List (Chain.Atom (Fin 4 → ℂ))} (hL : Lead (numTerms t H η (a :: hs)) C w)
    (hL' : Lead (numTerms t' (revSplit H) η (b :: hs')) C' w')
    (h1 : (flatMatD (revSplit H) d [(C', w')] * DiracModel4.γ (cvec (momentum 1))).trace =
      (flatMatD H d [(C, w)] * DiracModel4.γ (cvec (momentum 1))).trace)
    (h2 : (flatMatD (revSplit H) d [(C', w'.map (photonSub Γ.g.nH))] * DiracModel4.γ (cvec (momentum 1))).trace =
      (flatMatD H d [(C, w.map (photonSub Γ.g.nH))] * DiracModel4.γ (cvec (momentum 1))).trace) :
    quarkDISNumerator t' (revSplit H) η d = quarkDISNumerator t H η d := by
  have hab : a ≠ b := fun e => by rw [e, hfb] at hfa; cases hfa
  rw [numerator_of_lead t H η d hoc hb hL, hc]
  refine (numerator_of_lead t' (revSplit H) η d hoc' (b := a) ha hL').trans ?_
  rw [hc', hkin, quarkContraction_eq_trace t hab (by rw [hfa]; trivial) (by rw [hfb]; trivial) hTa hTb]
  have hfa' : CutGraph.isQuarkLike (Γ.rev.g.field a) := by change CutGraph.isQuarkLike (Γ.g.field a).dual; rw [hfa]; trivial
  have hfb' : CutGraph.isQuarkLike (Γ.rev.g.field b) := by change CutGraph.isQuarkLike (Γ.g.field b).dual; rw [hfb]; trivial
  have e := quarkContraction_eq_trace t' (a := b) (b := a) hab.symm hfb' hfa' hTb hTa
  rw [e, colSum_rev hK t t' a b]
  simp only [add_mul, smul_mul_assoc, Matrix.trace_add, Matrix.trace_smul]
  have hn : Γ.rev.g.nH = Γ.g.nH := rfl
  rw [hn, h1, h2]

/-- **[P4.h13.l11]** The word of a chain with three vertices and no gluon. -/
theorem lead_chain4 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {h0 h1 h2 h3 : Fin Γ.g.nH} {l1 l2 v1 v2 v3 : ℂ}
    {u1 u2 : List (Chain.Atom (Fin 4 → ℂ))} {b1 b2 b3 : Chain.Atom (Fin 4 → ℂ)}
    (L0 : Lead (quarkLineD t H η h0) 1 []) (L1 : Lead (quarkLineD t H η h1) l1 u1)
    (L2 : Lead (quarkLineD t H η h2) l2 u2) (L3 : Lead (quarkLineD t H η h3) 1 [])
    (V1 : Lead (vertexLineD t .metric [] (Γ.g.vtx h1) ++ ctVertexLineD t H .metric h1) v1 [b1])
    (V2 : Lead (vertexLineD t .metric [] (Γ.g.vtx h2) ++ ctVertexLineD t H .metric h2) v2 [b2])
    (V3 : Lead (vertexLineD t .metric [] (Γ.g.vtx h3) ++ ctVertexLineD t H .metric h3) v3 [b3]) :
    Lead (chainLineD t H η .metric [h0, h1, h2, h3] []) (v3 * l2 * v2 * l1 * v1) (b3 :: (u2 ++ b2 :: (u1 ++ [b1]))) := by
  have h := (L3.fmul (V3.fmul (L2.fmul (V2.fmul (L1.fmul (V1.fmul (L0.fmul (Lead.single (V := Fin 4 → ℂ) 1 [])))))))).fsmul 1
  simp only [List.nil_append, List.cons_append, one_mul, mul_one] at h
  have hc : v3 * l2 * v2 * l1 * v1 = v3 * (l2 * (v2 * (l1 * v1))) := by ring
  rw [hc]
  simpa only [chainLineD, chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr_cons,
    List.foldr_nil, List.map_nil, List.prod_nil, fone] using h

/-- **[P4.h13.l12]** The word of a chain with two vertices. -/
theorem lead_chain3 (t : Term Γ) (H : HardSplit Γ) (η : ℝ) {h0 h1 h2 : Fin Γ.g.nH} {l1 v1 v2 : ℂ}
    {u1 : List (Chain.Atom (Fin 4 → ℂ))} {b1 b2 : Chain.Atom (Fin 4 → ℂ)}
    (L0 : Lead (quarkLineD t H η h0) 1 []) (L1 : Lead (quarkLineD t H η h1) l1 u1) (L2 : Lead (quarkLineD t H η h2) 1 [])
    (V1 : Lead (vertexLineD t .metric [] (Γ.g.vtx h1) ++ ctVertexLineD t H .metric h1) v1 [b1])
    (V2 : Lead (vertexLineD t .metric [] (Γ.g.vtx h2) ++ ctVertexLineD t H .metric h2) v2 [b2]) :
    Lead (chainLineD t H η .metric [h0, h1, h2] []) (v2 * l1 * v1) (b2 :: (u1 ++ [b1])) := by
  have h := (L2.fmul (V2.fmul (L1.fmul (V1.fmul (L0.fmul (Lead.single (V := Fin 4 → ℂ) 1 [])))))).fsmul 1
  simp only [List.nil_append, List.cons_append, one_mul, mul_one] at h
  rw [mul_assoc]
  simpa only [chainLineD, chainElemsD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.foldr_cons,
    List.foldr_nil, List.map_nil, List.prod_nil, fone] using h

/-- **[P4.h13.l13]** The residue rule of the cut line [GE.11g]. -/
theorem lead_resCut (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = true) (hr : t.res ho = some .cut) :
    Lead (quarkLineD t H η ho) (if Γ.side (Γ.g.vtx ho) = true then 1 else -1) [] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    (((Lead.single 1 []).fsmul (if Γ.side (Γ.g.vtx ho) = true then 1 else -1)).fmul (Lead.single 1 [])))
  simp only [mul_one, one_mul, List.append_nil] at h
  simpa only [quarkLineD, hT, hc, hr, Bool.false_eq_true, ite_false, ite_true, hins, matLine_one, fone] using h

/-- **[P4.h13.l13]** The residue rule of the on-shell line [GE.11g]. -/
theorem lead_resProp (t : Term Γ) (hins : ∀ h, t.ins h = 1) (H : HardSplit Γ) (η : ℝ) {ho : Fin Γ.g.nH}
    (hT : (Γ.g.kind (Γ.g.vtx ho) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair ho)) == .target) = false)
    (hc : Canon.isCut Γ ho = false) (hr : t.res ho = some .prop) :
    Lead (quarkLineD t H η ho) (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I) [] := by
  have h := ((Lead.single (V := Fin 4 → ℂ) 1 []).fmul
    (((Lead.single 1 []).fsmul (Chain.sideConj (Γ.side (Γ.g.vtx ho)) I)).fmul (Lead.single 1 [])))
  simp only [mul_one, one_mul, List.append_nil] at h
  simpa only [quarkLineD, hT, hc, hr, Bool.false_eq_true, ite_false, hins, matLine_one, fone] using h

end DISFact.GE
