import DISFact.Assembly.OrderOneWard
import DISFact.Regions.Examples
import DISFact.Assembly.PartnerIdentityRegroup

/-! # Membership of the order-one representatives

The cut-adjacent DIS representative [P4.h8.d1] is an order-one DIS graph and the one-emission
Wilson representative [P4.h8.d2] is an order-one PDF graph for its parton. These are the
membership facts behind the classifications [P4.h8.s1] and [P4.h8.s2]. -/

namespace DISFact

open _root_.DISFact.GE Classical

variable {nf : ℕ}

/-- **[P4.h8.s1.m1]** The cut-adjacent representative is a DIS cut graph. -/
theorem orderOneAdjacentGraph_isDIS (f : Fin nf) (left anti : Bool) :
    (orderOneAdjacentGraph f left anti).IsDIS := by
  cases anti <;> cases left
  all_goals exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by
            intro v sig hsig
            fin_cases v <;> cases hsig
            all_goals first
              | exact .inl rfl
              | exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
              | exact .inl (show ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
              | exact .inl (show ({.quark f, .antiquark f} : Multiset (FieldKind nf)) = _
                  from Multiset.cons_swap _ _ _)
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      currents := ⟨f, f, 1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
        intro u f'' hu; fin_cases u <;> simp_all⟩
      no_eikonal := by intro v; fin_cases v <;> simp
      no_pdfOp := by intro v a; fin_cases v <;> simp
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      target_cut := by
        intro v hv s; fin_cases v <;> simp at hv
        cases s; exacts [⟨1, rfl, rfl⟩, ⟨0, rfl, rfl⟩]
      photon_reach := by
        intro v hv; fin_cases v
        · simp at hv
        · exact ⟨1, f, rfl, .refl⟩
        · exact ⟨2, f, rfl, .refl⟩
        · exact ⟨1, f, rfl, .single ⟨by simp, by simp, 7, rfl, rfl⟩⟩
      no_target_leg := CutGraph.noTargetLegCorrection_of_two_lines _ fun v hv => by
        fin_cases v <;> simp [CutGraph.LegVertexOK] at hv
        exact ⟨(7 : Fin 10), (8 : Fin 10), by simp, rfl, rfl, by simp [CutGraph.LegVertexOK],
          by simp [CutGraph.LegVertexOK]⟩ }

/-- **[P4.h8.s1.m2]** The cut-adjacent representative carries one power of `g_s`. -/
theorem orderOneAdjacentGraph_gPower (f : Fin nf) (left anti : Bool) :
    (orderOneAdjacentGraph f left anti).g.gPower = 1 := by
  simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]

/-- **[P4.h8.s1.m3]** The cut-adjacent representative is an order-one DIS graph. -/
theorem orderOneAdjacentGraph_mem_disGraphs (f : Fin nf) (left anti : Bool) :
    orderOneAdjacentGraph f left anti ∈ disGraphs nf 1 := by
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨orderOneAdjacentGraph_isDIS f left anti, orderOneAdjacentGraph_gPower f left anti⟩

/-- **[P4.h8.s2.m1]** The parton of the one-emission Wilson representative. -/
abbrev orderOneParton (f : Fin nf) (anti : Bool) : Parton nf :=
  if anti then Parton.antiquark f else Parton.quark f

/-- **[P4.h8.s2.m2]** Every eikonal half-edge of the one-emission Wilson representative lies on
the operator-to-cut path through the emission. -/
private theorem orderOneWilsonGraph_wilson_paths (f : Fin nf) (left anti : Bool) :
    ∀ h, (orderOneWilsonGraph f left anti).g.field h = .eikonal →
      (orderOneWilsonGraph f left anti).OnWilsonPath (orderOneParton f anti) h := by
  intro h hh
  have hne {Γ : CutGraph nf} {a b : Fin Γ.g.nH} (hab : a.val ≠ b.val) : a ≠ b :=
    fun e => hab (congrArg Fin.val e)
  cases left
  · -- the path starts at the right operator (half-edge 6) and is cut at 7
    have hstep : (orderOneWilsonGraph f false anti).WilsonStep 6 7 := by
      cases anti <;> exact ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
    have hcut : (orderOneWilsonGraph f false anti).IsCutEikonal 7 :=
      ⟨by simp [CutGraph.IsCut], by cases anti <;> rfl⟩
    have he : h = 4 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by
      cases anti <;> fin_cases h <;> simp_all [FieldKind.dual]
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨6, 7, 7, rfl, by cases anti <;> rfl, .single hstep, .inr rfl, .refl, hcut⟩
    · exact ⟨6, 6, 7, rfl, by cases anti <;> rfl, .refl, .inl rfl, .single hstep, hcut⟩
    · exact ⟨6, 7, 7, rfl, by cases anti <;> rfl, .single hstep, .inl rfl, .refl, hcut⟩
    · exact ⟨6, 6, 7, rfl, by cases anti <;> rfl, .refl, .inr rfl, .single hstep, hcut⟩
  · -- the path starts at the left operator (half-edge 4) and is cut at 8
    have hstep : (orderOneWilsonGraph f true anti).WilsonStep 4 8 := by
      cases anti <;> exact ⟨rfl, by simp [CutGraph.IsCut], rfl, rfl, hne (Nat.ne_of_beq_eq_false rfl), rfl⟩
    have hcut : (orderOneWilsonGraph f true anti).IsCutEikonal 8 :=
      ⟨by simp [CutGraph.IsCut], by cases anti <;> rfl⟩
    have he : h = 4 ∨ h = 6 ∨ h = 7 ∨ h = 8 := by
      cases anti <;> fin_cases h <;> simp_all [FieldKind.dual]
    rcases he with rfl | rfl | rfl | rfl
    · exact ⟨4, 4, 8, rfl, by cases anti <;> rfl, .refl, .inl rfl, .single hstep, hcut⟩
    · exact ⟨4, 8, 8, rfl, by cases anti <;> rfl, .single hstep, .inr rfl, .refl, hcut⟩
    · exact ⟨4, 4, 8, rfl, by cases anti <;> rfl, .refl, .inr rfl, .single hstep, hcut⟩
    · exact ⟨4, 8, 8, rfl, by cases anti <;> rfl, .single hstep, .inl rfl, .refl, hcut⟩

/-- **[P4.h8.s2.m3]** The one-emission Wilson representative is a PDF cut graph for its parton
(decision B22 (a): the left operator carries `a.dual`, the right one `a`). -/
theorem orderOneWilsonGraph_isPDF (f : Fin nf) (left anti : Bool) :
    (orderOneWilsonGraph f left anti).IsPDF (orderOneParton f anti) := by
  cases anti <;> cases left
  all_goals exact
    { wf :=
        { no_external := by intro h; fin_cases h <;> simp
          dual := by intro h; fin_cases h <;> rfl
          no_target_selfloop := by intro h; fin_cases h <;> simp
          signature := by
            intro v sig hsig
            fin_cases v
            · cases hsig
            · exact .inr ⟨_, rfl, rfl⟩
            · cases hsig; exact .inl rfl
            · cases hsig; exact .inl rfl
          ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
          connected := FGraph.connected_of_root _ 0 fun v => by
            fin_cases v
            · rfl
            · exact .single ⟨0, rfl, rfl⟩
            · exact .single ⟨1, rfl, rfl⟩
            · exact .single ⟨2, rfl, rfl⟩ }
      one_target := Finset.card_eq_one.mpr ⟨0, by
        ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
      ops := ⟨1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
        intro u b hu; fin_cases u <;> simp_all⟩
      no_current := by intro v; fin_cases v <;> rfl
      op_orient := by
        intro h hk he; fin_cases h <;> simp_all [orderOneParton, Parton.toField, FieldKind.dual]
      cut_ok := by intro h _; fin_cases h <;> trivial
      target_side := by intro v hv; fin_cases v <;> simp_all
      wilson_reach := by
        intro v t ht
        have h : t = 0 := by fin_cases t <;> simp_all
        subst t
        fin_cases v
        · rfl
        · exact .single ⟨3, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩
        · exact .single ⟨5, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩
        · exact .single ⟨9, rfl, rfl, fun h => by simp [CutGraph.IsCutEikonal, FieldKind.dual] at h⟩
      wilson_paths := orderOneWilsonGraph_wilson_paths _ _ _
      no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
        fin_cases v <;> simp [CutGraph.LegVertexOK] at hv }

/-- **[P4.h8.s2.m4]** The one-emission Wilson representative carries one power of `g_s`. -/
theorem orderOneWilsonGraph_gPower (f : Fin nf) (left anti : Bool) :
    (orderOneWilsonGraph f left anti).g.gPower = 1 := by
  simp [FGraph.gPower, Fin.sum_univ_four, VertexKind.gPower]

/-- **[P4.h8.s2.m5]** The one-emission Wilson representative is an order-one PDF graph. -/
theorem orderOneWilsonGraph_mem_pdfGraphs (f : Fin nf) (left anti : Bool) :
    orderOneWilsonGraph f left anti ∈ pdfGraphs nf (orderOneParton f anti) 1 := by
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
  exact ⟨orderOneWilsonGraph_isPDF f left anti, orderOneWilsonGraph_gPower f left anti⟩

/-! ### Labelling classes -/

/-- **[P4.h8.s1.m4]** A target leg of species `φ` whose partner lies left of the cut. -/
def HasLeftTargetLeg (Γ : CutGraph nf) (φ : FieldKind nf) : Prop :=
  ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = true ∧ Γ.g.field h = φ

/-- **[P4.h8.s1.m5]** `HasLeftTargetLeg` is invariant under relabelling. -/
theorem hasLeftTargetLeg_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (φ : FieldKind nf) :
    HasLeftTargetLeg (Γ.relabel σV σH) φ ↔ HasLeftTargetLeg Γ φ := by
  constructor
  · rintro ⟨h, hk, hs, hf⟩
    exact ⟨σH.symm h, by simpa [CutGraph.relabel] using hk,
      by simpa [CutGraph.relabel] using hs, by simpa [CutGraph.relabel] using hf⟩
  · rintro ⟨h, hk, hs, hf⟩
    exact ⟨σH h, by simpa [CutGraph.relabel] using hk,
      by simpa [CutGraph.relabel] using hs, by simpa [CutGraph.relabel] using hf⟩

/-- **[P4.h8.s1.m6]** A vertex of kind `k` on side `s`. -/
def HasSideVtx (Γ : CutGraph nf) (k : VertexKind nf) (s : Bool) : Prop :=
  ∃ v, Γ.g.kind v = k ∧ Γ.side v = s

/-- **[P4.h8.s1.m7]** `HasSideVtx` is invariant under relabelling. -/
theorem hasSideVtx_relabel (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV))
    (σH : Equiv.Perm (Fin Γ.g.nH)) (k : VertexKind nf) (s : Bool) :
    HasSideVtx (Γ.relabel σV σH) k s ↔ HasSideVtx Γ k s := by
  constructor
  · rintro ⟨v, hk, hs⟩
    exact ⟨σV.symm v, hk, hs⟩
  · rintro ⟨v, hk, hs⟩
    exact ⟨σV v, by simpa [CutGraph.relabel] using hk, by simpa [CutGraph.relabel] using hs⟩

/-- **[P4.h8.s1.m8]** Both invariants transfer between two labelling classes sharing a graph. -/
private theorem invariants_of_mem_labellings {Γ Γ₀ Γ₁ : CutGraph nf}
    (h₀ : Γ ∈ CtGraphs.labellings Γ₀) (h₁ : Γ ∈ CtGraphs.labellings Γ₁) :
    (∀ k s, HasSideVtx Γ₀ k s → HasSideVtx Γ₁ k s) ∧
      (∀ φ, HasLeftTargetLeg Γ₀ φ → HasLeftTargetLeg Γ₁ φ) := by
  obtain ⟨σ, -, rfl⟩ := Finset.mem_image.mp h₀
  obtain ⟨τ, -, he⟩ := Finset.mem_image.mp h₁
  refine ⟨fun k s h => ?_, fun φ h => ?_⟩
  · have := (hasSideVtx_relabel Γ₀ σ.1 σ.2 k s).2 h
    rw [← he] at this
    exact (hasSideVtx_relabel Γ₁ τ.1 τ.2 k s).1 this
  · have := (hasLeftTargetLeg_relabel Γ₀ σ.1 σ.2 φ).2 h
    rw [← he] at this
    exact (hasLeftTargetLeg_relabel Γ₁ τ.1 τ.2 φ).1 this

/-- **[P4.h8.s1.m9]** The labelling classes of the cut-adjacent representatives are disjoint. -/
theorem eq_of_mem_orderOneAdjacentLabellings {Γ : CutGraph nf} {f f' : Fin nf}
    {left left' anti anti' : Bool}
    (h : Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph f left anti))
    (h' : Γ ∈ CtGraphs.labellings (orderOneAdjacentGraph f' left' anti')) :
    f' = f ∧ left' = left ∧ anti' = anti := by
  obtain ⟨hv, hl⟩ := invariants_of_mem_labellings h h'
  obtain ⟨v, hvk, hvs⟩ := hv (.qqg f) left ⟨3, rfl, rfl⟩
  obtain ⟨e, hek, hes, hef⟩ := hl (if anti then .antiquark f else .quark f)
    ⟨0, rfl, rfl, by cases anti <;> rfl⟩
  have hf : f' = f ∧ left' = left := by
    fin_cases v <;> simp_all
  obtain ⟨rfl, rfl⟩ := hf
  refine ⟨rfl, rfl, ?_⟩
  cases anti <;> cases anti' <;> cases left' <;> fin_cases e <;> simp_all [FieldKind.dual]

/-- **[P4.h8.s2.m6]** The labelling classes of the one-emission Wilson representatives of one
parton are disjoint (the emission side is an invariant). -/
theorem eq_of_mem_orderOneWilsonLabellings {Γ : CutGraph nf} {f : Fin nf}
    {left left' anti : Bool}
    (h : Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left anti))
    (h' : Γ ∈ CtGraphs.labellings (orderOneWilsonGraph f left' anti)) : left' = left := by
  obtain ⟨hv, -⟩ := invariants_of_mem_labellings h h'
  obtain ⟨v, hvk, hvs⟩ := hv .eikonalG left ⟨3, rfl, rfl⟩
  fin_cases v <;> simp_all

/-- **[P4.h8.s1.m10]** The labellings of a cut-adjacent representative are order-one DIS
graphs. -/
theorem orderOneAdjacentLabellings_subset (f : Fin nf) (left anti : Bool) :
    CtGraphs.labellings (orderOneAdjacentGraph f left anti) ⊆ disGraphs nf 1 := by
  intro Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  have h₀ := orderOneAdjacentGraph_mem_disGraphs f left anti
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
  exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩

/-- **[P4.h8.s2.m7]** The labellings of a one-emission Wilson representative are order-one PDF
graphs for its parton. -/
theorem orderOneWilsonLabellings_subset (f : Fin nf) (left anti : Bool) :
    CtGraphs.labellings (orderOneWilsonGraph f left anti) ⊆
      pdfGraphs nf (orderOneParton f anti) 1 := by
  intro Γ hΓ
  obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
  have h₀ := orderOneWilsonGraph_mem_pdfGraphs f left anti
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
  exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩

/-- **[P4.h8.s2.m8]** Partons are the gluon or a flavour with a fermion orientation. -/
def partonOptionEquiv : Option (Fin nf × Bool) ≃ Parton nf where
  toFun
    | none => .gluon
    | some p => orderOneParton p.1 p.2
  invFun
    | .quark f => some (f, false)
    | .antiquark f => some (f, true)
    | .gluon => none
  left_inv := by
    rintro (_ | ⟨f, _ | _⟩) <;> rfl
  right_inv := by
    rintro (f | f | _) <;> rfl

/-- **[P4.h8.s2.m9]** A sum over partons splits into the gluon and the quark/antiquark terms. -/
theorem sum_parton_eq {M : Type*} [AddCommMonoid M] (g : Parton nf → M) :
    ∑ a : Parton nf, g a = g .gluon + ∑ p : Fin nf × Bool, g (orderOneParton p.1 p.2) := by
  rw [← Fintype.sum_equiv partonOptionEquiv (fun o => g (partonOptionEquiv o)) g
    (fun _ => rfl), Fintype.sum_option]
  rfl

end DISFact
