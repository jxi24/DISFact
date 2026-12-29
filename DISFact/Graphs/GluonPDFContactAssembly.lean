import DISFact.Graphs.GluonPDFTadpoleContractions
import DISFact.Graphs.GluonPDFTadpoleSelector

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval Model.SM Classical

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** Real gluon-target placements with either two contacts
or a contact and a certified Wilson emission across the physical cut. -/
def ordinaryRealContact (G : CutGraph nf) : Prop :=
  partonicTreeLegs G .gluon ∧ (G.g.gluonContacts.card = 2 ∨
    (G.g.gluonContacts.card = 1 ∧ Nonempty (MixedPorts G)))

/-- **[G.38]** If all interaction vertices lie across the cut from a
contact, its target attachment and Wilson slot leave only one physical
cut representative, in the orientation used by the real selector. -/
theorem ContactSlots.sole_cut {v : Fin Γ.g.nV} (s : ContactSlots Γ v)
    (ok : Γ.IsGluonPDF) (target : Γ.g.kind (Γ.g.vtx (Γ.g.pair s.b)) = .target)
    (cut : Canon.isCut Γ s.c = true)
    (free : ∀ u, Γ.side u = Γ.side v → (Γ.g.kind u).gPower = 0) :
    cutReps (Γ := Γ) = [if Γ.side v then s.c else Γ.g.pair s.c] := by
  have physical : Γ.IsCut s.c := by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using cut
  obtain ⟨hc, hs, hf⟩ := cut_to_left ok s.c physical .gluon rfl s.hc v s.free.1
  have nt := physical.1
  rw [s.free.1] at nt
  have pv := (free_vertex ok v (free v rfl)).resolve_left nt
  have unique (k) (no : Γ.g.kind (Γ.g.vtx k) ≠ .target)
      (other : Γ.g.kind (Γ.g.vtx (Γ.g.pair k)) ≠ .target)
      (side : Γ.side (Γ.g.vtx k) = Γ.side v) (ordinary : Γ.g.field k ≠ .eikonal) : k = s.c := by
    have pk := (free_vertex ok _ (free _ side)).resolve_left no
    have vk := operator_same_side ok _ _ pk pv side
    rcases s.cases_gluon k vk (ok.op_orient k pk ordinary) with b | c
    · exact (other (by rw [b, target])).elim
    · exact c
  unfold cutReps
  refine filter_eq_singleton_of_unique (List.nodup_finRange _) (List.mem_finRange _) ?_ ?_
  · simp [hc, hs, hf]
  intro h _ test
  simp only [Bool.and_eq_true, bne_iff_ne] at test
  have ch : Γ.IsCut h := by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using test.1.1
  cases side : Γ.side v
  · have right : Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side v := by
      have opp := ch.2.2
      rw [test.1.2] at opp
      cases e : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
    have ordinary : Γ.g.field (Γ.g.pair h) ≠ .eikonal := by
      rw [ok.wf.dual]
      have ne := test.2
      cases f : Γ.g.field h <;> simp [f, FieldKind.dual] at ne ⊢
    have eq := unique (Γ.g.pair h) ch.2.1 (by rw [Γ.g.pair_invol]; exact ch.1) right ordinary
    simp [← eq, Γ.g.pair_invol]
  · exact unique h ch.1 ch.2.1 (test.1.2.trans side.symm) test.2

/-- **[G.38]** Both ordinary real placements have exactly one physical
cut. Any subsequent selector failure concerns the routing, the Wilson
measurement, the external point or the hard direction. -/
theorem ordinaryRealContact_singleton (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (sector : ordinaryRealContact Γ) : ∃ h, cutReps (Γ := Γ) = [h] := by
  rcases sector with ⟨legs, count | ⟨count, ⟨p⟩⟩⟩
  · obtain ⟨p⟩ := double_ports ok order count legs
    refine ⟨_, p.s.sole_cut ok p.targetL p.cut ?_⟩
    intro u _
    have := Γ.g.gPower_kind_le u
    unfold FGraph.gluonPower at order
    omega
  obtain ⟨x, _, only⟩ := one_contact_vertex ok order count
  have emission : Γ.g.kind (Γ.g.vtx p.far) = .eikonalG := by
    rw [p.step.2.2.2.1, p.step.2.2.1]
  have vx : Γ.g.vtx p.far = x := by
    by_contra ne
    have z := only _ ne
    simp [emission, VertexKind.gPower] at z
  have cut : Γ.IsCut p.s.c := by simpa [Canon.isCut, CutGraph.IsCut, and_assoc] using p.cut
  have opp := cut.2.2
  rw [p.s.free.1, p.emission, vx] at opp
  refine ⟨_, p.s.sole_cut ok p.target p.cut ?_⟩
  intro u side
  exact only u (fun eq => opp (by rw [← side, eq]))

/-- **[G.38]** Remaining single contacts after the ordinary real
placements and cubic gluon sector have been evaluated. -/
def remainingSingle (G : CutGraph nf) : Prop :=
  partonicTreeLegs G .gluon ∧ G.g.gluonContacts.card = 1 ∧
    ¬ Nonempty (MixedPorts G) ∧ ¬ oneContactCubic G

/-- **[G.38]** The sole interaction in a remaining single contact is
a Wilson emission, a ghost vertex or a quark vertex. In the last two
cases every matter propagator is an uncut self-loop. -/
theorem remainingSingle_interaction (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (remaining : remainingSingle Γ) :
    ∃ u, (Γ.g.kind u = .eikonalG ∨ Γ.g.kind u = .ghost ∨ ∃ f, Γ.g.kind u = .qqg f) ∧
      (∀ v, v ≠ u → (Γ.g.kind v).gPower = 0) ∧
      ∀ h, Γ.g.field h ≠ .gluon → Γ.g.field h ≠ .eikonal →
        Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u ∧ ¬ Γ.IsCut h := by
  obtain ⟨legs, count, _, free⟩ := remaining
  obtain ⟨u, kind, unique⟩ := one_contact_vertex ok order count
  refine ⟨u, ?_, unique, ?_⟩
  · rcases kind with wire | cubic | other
    · exact .inl wire
    · obtain ⟨v, eq⟩ := Finset.card_eq_one.mp count
      have mem : v ∈ Γ.g.gluonContacts := by rw [eq]; simp
      exact (free ⟨legs, count, u, v, cubic, (Finset.mem_filter.mp mem).2⟩).elim
    · exact .inr other
  intro h hg he
  have atU : Γ.g.vtx h = u := by
    by_contra ne
    exact matter_incident ok legs h hg he (unique _ ne)
  obtain ⟨_, same, uncut⟩ := matter_loop ok legs order count h hg he
  exact ⟨atU, same.trans atU, uncut⟩

/-- **[G.38]** Kinematic support for a real contact contribution.
The Wilson and physical measurements must both vary along the unique
hard direction at the pinned external point. -/
def RealContactSupport (G : CutGraph nf) (q : LC) : Prop :=
  ∃ R w h l r L c, routing G = some R ∧ pdfCutLine G = some w ∧
    cutReps (Γ := G) = [h] ∧ externalPoint R q = some (l, r, L) ∧
    hardDirs R = [c] ∧ cutSlope R c w ≠ 0 ∧ cutSlope R c h ≠ 0

/-- **[G.38]** Failure of the real selector is purely kinematic and
independent of the numerator, fraction and regulator. -/
theorem realBaseIntegral_none_iff (kin : Kin nf)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (z : ℝ) (ε : ℂ) :
    realBaseIntegral kin num z ε = none ↔ ¬ RealContactSupport Γ kin.q := by
  constructor
  · rintro failed ⟨R, w, h, l, r, L, c, route, wire, cut, pin, slopes⟩
    have dir := (realDirection_iff R w h c).mpr slopes
    simp [realBaseIntegral, route, wire, cut, pin, dir] at failed
  intro absent
  unfold realBaseIntegral
  split
  · rename_i R w h route wire cut
    split
    · rename_i l r L c pin dir
      exact (absent ⟨R, w, h, l, r, L, c, route, wire, cut, pin,
        (realDirection_iff R w h c).mp dir⟩).elim
    · rfl
  · rfl

/-- **[G.38]** A cubic tadpole is outside the real selector's support
for every external momentum, including when its third leg is cut. -/
theorem cubicLoop_no_support (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u) (q : LC) :
    ¬ RealContactSupport Γ q := by
  rintro ⟨R, w, k, _, _, _, c, _, _, cut, _, _, _, slope⟩
  have row := cubicLoop_singleton_row ok legs order count u v hu hv loop k cut R
  exact slope (by simp [cutSlope, row])

/-- **[G.38]** Insert the ordinary contact tensor at the routed base
term. The auxiliary numerator supplies all other real topologies. -/
noncomputable def contactRealKernel (g z : ℝ)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (t : Term Γ) : HardSplit Γ → ℝ → ℂ → ℂ :=
  if ordinary : ∀ h, t.gnum h ≠ .kGluon then realKernel t ordinary g z (num t) else num t

/-- **[G.38]** On the two ordinary real placements the actual routed
integral is zero whenever defined. Changing the numerator preserves
failure of the kinematic selector in both directions. -/
theorem contactRealKernel_integral (ok : Γ.IsGluonPDF) (order : Γ.g.gluonPower = 2)
    (sector : ordinaryRealContact Γ) (kin : Kin nf) (g z : ℝ) (ε : ℂ)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) :
    realBaseIntegral kin (contactRealKernel g z num) z ε =
      (realBaseIntegral kin num z ε).map (fun _ => 0) := by
  unfold realBaseIntegral
  split
  · rename_i R w h _ _ _
    split
    · rename_i l k L c _ _
      have ordinary : ∀ b, (Term.base kin R).gnum b ≠ .kGluon := by simp [Term.base]
      have zero := real_reduction (Term.base kin R) ordinary L c w h g z
        (num (Term.base kin R)) ε ok order sector.1
      rw [ite_eq_left sector.2] at zero
      simp only [contactRealKernel, dite_eq_left ordinary, zero, Option.map_some]
    · rfl
  · rfl

/-- **[G.38]** Evaluate a cubic self-loop with the external density
labels selected by the routing. A singular real cut goes through the
slope guard of the regulated integral. -/
noncomputable def routedAssignment (kin : Kin nf) (u : Fin Γ.g.nV)
    (contract : CubicContraction Γ) (z μ : ℝ) (ε : ℂ) : Option (ℂ × ℂ) :=
  match routing Γ, pdfCutLine Γ with
  | some R, some w =>
    match externalPoint R kin.q, hardShape R with
    | some (l, r, L), .one _ c =>
      let num := cubicAssignmentNumerator u l r contract
      match cutReps (Γ := Γ) with
      | [] => (virtualEndpoint kin num μ ε).map fun x => (x, 0)
      | [k] =>
        let t := Term.base kin R
        some (0, pdfReal radialDimReg t L c w k (num t) z ε)
      | _ => none
    | _, _ => none
  | _, _ => none

/-- **[G.38]** Routing and the assignment sum determine both components
even though the ordinary real selector cannot support this topology. -/
theorem routedAssignment_zero (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (u v : Fin Γ.g.nV) (hu : Γ.g.kind u = .ggg) (hv : Γ.g.IsGluonContact v)
    (loop : ∃ h, Γ.g.vtx h = u ∧ Γ.g.vtx (Γ.g.pair h) = u)
    (kin : Kin nf) (contract : CubicContraction Γ) (z μ : ℝ) (ε : ℂ) :
    routedAssignment kin u contract z μ ε = some 0 := by
  obtain ⟨R, w, l, r, L, i, route, wire, pin, shape, branch⟩ :=
    cubicAssignment_routed ok legs order count u v hu hv loop kin contract z μ ε
  rcases branch with ⟨cuts, virt⟩ | ⟨k, cuts, real⟩
  · simp only [routedAssignment, route, wire, pin, shape, cuts, virt, Option.map_some]
    rfl
  · simp only [routedAssignment, route, wire, pin, shape, cuts, real]
    rfl

/-- **[G.38]** Use the explicit internal gluon and density sums on the
tadpole branch and the existing cubic rules on all other graphs. -/
noncomputable def assignmentComponents (G : CutGraph nf) (kin : Kin nf) (g : ℝ)
    (p e : LC) (z μ : ℝ) (ε : ℂ) (contract : CubicContraction G)
    (rest : ℂ × ℂ) : Option (ℂ × ℂ) :=
  if t : oneContactCubic G ∧ ∃ u, G.g.kind u = .ggg ∧
      ∃ h, G.g.vtx h = u ∧ G.g.vtx (G.g.pair h) = u then
    routedAssignment kin t.2.choose contract z μ ε
  else cubicComponents G kin g p e z μ ε rest

/-- **[G.38]** The assignment evaluation agrees with the one-contact
reduction independently of the remaining Lorentz contraction. -/
theorem assignmentComponents_eq (member : Γ ∈ gluonPDFGraphs nf 2)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (contract : CubicContraction Γ) (rest : ℂ × ℂ) :
    assignmentComponents Γ kin g p e z μ ε contract rest =
      some (if oneContactCubic Γ then 0 else rest) := by
  unfold assignmentComponents
  split
  · rename_i t
    rw [ite_eq_left t.1]
    obtain ⟨legs, count, _, v, _, hv⟩ := t.1
    simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at member
    exact routedAssignment_zero member.1 legs member.2 count _ v t.2.choose_spec.1 hv
      t.2.choose_spec.2 kin contract z μ ε
  · rename_i absent
    have other := oneContactComponents_eq member kin hx gauge g p e hp he z μ ε 0 0 rest
    simpa only [oneContactComponents, dite_eq_right absent] using other

/-- **[G.38]** Assemble the gluon-target endpoint and real profile.
Ordinary real placements use their routed contact tensors. The other
graphs pass through the one-contact cubic evaluator. -/
noncomputable def contactComponents (G : CutGraph nf) (kin : Kin nf) (g : ℝ)
    (p e : LC) (z μ : ℝ) (ε : ℂ)
    (contract : CubicContraction G)
    (num : Term G → HardSplit G → ℝ → ℂ → ℂ) (rest : ℂ × ℂ) : Option (ℂ × ℂ) :=
  if ordinaryRealContact G then
    (realBaseIntegral kin (contactRealKernel g z num) z ε).map fun x => (0, x)
  else if partonicTreeLegs G .gluon then
    assignmentComponents G kin g p e z μ ε contract rest
  else some 0

/-- **[G.38]** The only possible failures in the assembled value are
unsupported real placements. Among successful evaluations only the
linear and remaining single-contact terms retain their input. -/
theorem contactComponents_value (member : Γ ∈ gluonPDFGraphs nf 2)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (contract : CubicContraction Γ)
    (num : Term Γ → HardSplit Γ → ℝ → ℂ → ℂ) (rest failure : ℂ × ℂ) :
    (contactComponents Γ kin g p e z μ ε contract num rest).getD failure =
      (if Γ.g.gluonContacts.card = 0 then
        if partonicTreeLegs Γ .gluon then rest else 0 else 0) +
      (if remainingSingle Γ then rest else 0) +
      (if ordinaryRealContact Γ ∧ realBaseIntegral kin num z ε = none then failure else 0) := by
  have data := member
  simp only [gluonPDFGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at data
  unfold contactComponents
  by_cases sector : ordinaryRealContact Γ
  · rw [ite_eq_left sector, contactRealKernel_integral data.1 data.2 sector]
    have nz : Γ.g.gluonContacts.card ≠ 0 := by rcases sector.2 with h | ⟨h, _⟩ <;> omega
    have absent : ¬ remainingSingle Γ := by
      rintro ⟨_, count, no, _⟩
      rcases sector.2 with h | ⟨_, ports⟩
      · omega
      · exact no ports
    cases realBaseIntegral kin num z ε <;> simp [nz, absent, sector]
  simp only [sector, ite_false, false_and, add_zero]
  by_cases legs : partonicTreeLegs Γ .gluon
  · rw [ite_eq_left legs, assignmentComponents_eq member kin hx gauge g p e hp he]
    have bound := data.1.contacts_le_two
    have two : Γ.g.gluonContacts.card ≠ 2 := fun h => sector ⟨legs, .inl h⟩
    by_cases count : Γ.g.gluonContacts.card = 1
    · have no : ¬ Nonempty (MixedPorts Γ) := fun h => sector ⟨legs, .inr ⟨count, h⟩⟩
      by_cases cubic : oneContactCubic Γ <;>
        simp [remainingSingle, legs, count, no, cubic]
    · have zero : Γ.g.gluonContacts.card = 0 := by omega
      have nc : ¬ oneContactCubic Γ := fun h => count h.2.1
      simp [remainingSingle, legs, zero, nc]
  · simp [legs, remainingSingle]

/-- **[G.38]** Separate the linear gluon PDF enumeration and retain
only unresolved single contacts and explicit real selector failures.
The fallback may vary independently at each graph label. -/
theorem sum_contactComponents (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (p e : LC) (hp : p.plus = 0) (he : e.plus = 0) (z μ : ℝ) (ε : ℂ)
    (contract : ∀ G : CutGraph nf, CubicContraction G)
    (num : ∀ G : CutGraph nf, Term G → HardSplit G → ℝ → ℂ → ℂ)
    (rest failure : CutGraph nf → ℂ × ℂ) :
    (∑ G ∈ gluonPDFGraphs nf 2,
      (contactComponents G kin g p e z μ ε (contract G) (num G) (rest G)).getD (failure G)) =
      (∑ G ∈ (pdfGraphs nf .gluon 2).filter (fun G => partonicTreeLegs G .gluon), rest G) +
      (∑ G ∈ (gluonPDFGraphs nf 2).filter remainingSingle, rest G) +
      ∑ G ∈ (gluonPDFGraphs nf 2).filter (fun G =>
        ordinaryRealContact G ∧ ¬ RealContactSupport G kin.q), failure G := by
  rw [← gluonPDFGraphs_linear nf 2]
  simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun G member => ?_
  simp only [← realBaseIntegral_none_iff kin (num G) z ε]
  exact contactComponents_value member kin hx gauge g p e hp he z μ ε
    (contract G) (num G) (rest G) (failure G)

end DISFact.GluonPDF
