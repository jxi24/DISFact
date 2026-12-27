import DISFact.Assembly.OrderOnePdfVanish
import DISFact.Renorm.Hypotheses

/-! # The tree-level gluon PDF vanishes

The PDF chain [GE.E32] does not cover the gluon operator, so the pre-integrand of every
gluon-operator graph is `0` [P4.g0.a]. At order zero no hard loop avoids the target [P4.g0.c], so
the graph values and the bare gluon PDF are `0` [P4.g0]. -/

namespace DISFact

open _root_.DISFact.GE

variable {th : QCDTheory} {D : DimReg}

/-- **[P4.g0.a]** A PDF term whose graph has a gluon operator is outside the scope of the PDF
chain [GE.E32], at every order, so its pre-integrand [GE.E26a] is `0`. -/
theorem pdfPreIntegrandD_eq_zero_of_gluonOp {nf : ℕ} {Γ : CutGraph nf}
    (hP : Γ.IsPDF .gluon) (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) :
    pdfPreIntegrandD t H η d = 0 := by
  obtain ⟨v, w, -, hv, hw, -, -, huniq⟩ := hP.ops
  have hkind : ∀ u a, Γ.g.kind u = .pdfOp a → a = .gluon := by
    intro u a hu
    rcases huniq u a hu with rfl | rfl
    · rw [hv] at hu; cases hu; rfl
    · rw [hw] at hu; cases hu; rfl
  have hc : pdfChain t = none := by
    unfold pdfChain
    dsimp only
    split
    · rename_i a _ vT _ _
      split
      · rename_i s h0 hs _
        split
        · split
          · rw [ite_eq_right_iff]
            intro h
            exfalso
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            have ha := hkind _ _ h.1.1.1.2
            subst ha
            simp at hs
          · rfl
        · rfl
      · rfl
    · rfl
  unfold pdfPreIntegrandD
  rw [hc]

/-- **[P4.g0.b]** If a graph has only the target `t` and two operators `v`, `w`, some leg of `v`
ends on the target: otherwise `v` and `w` would be joined to each other only. -/
theorem exists_op_leg_target {nf : ℕ} {Γ : CutGraph nf} {b : Parton nf} (hP : Γ.IsPDF b)
    {t v w : Fin Γ.g.nV} (ht : Γ.g.kind t = .target) (hv : Γ.g.kind v = .pdfOp b)
    (hw : Γ.g.kind w = .pdfOp b) (hcover : ∀ u, u = t ∨ u = v ∨ u = w) :
    ∃ e, Γ.g.vtx e = v ∧ Γ.g.vtx (Γ.g.pair e) = t := by
  by_contra hn
  push Not at hn
  obtain ⟨y, e, hy, he, hfy, hfe, hve⟩ := pdf_op_legs hP hv
  obtain ⟨q, f, -, -, -, -, hwf⟩ := pdf_op_legs hP hw
  have hye : Γ.g.field (Γ.g.pair y) ≠ .eikonal := by
    rw [hP.wf.dual, hfy]
    split <;> cases b <;> simp [Parton.toField, FieldKind.dual]
  have hpye : Γ.g.pair y ≠ e := fun h => hye (h ▸ hfe)
  have hpey : Γ.g.pair e ≠ y := fun h => hpye (by rw [← h, Γ.g.pair_invol])
  have hyw : Γ.g.vtx (Γ.g.pair y) = w := by
    rcases hcover (Γ.g.vtx (Γ.g.pair y)) with h | h | h
    · exact absurd h (hn y hy)
    · exact ((hve _ h).elim (hP.wf.no_external y) hpye).elim
    · exact h
  have hew : Γ.g.vtx (Γ.g.pair e) = w := by
    rcases hcover (Γ.g.vtx (Γ.g.pair e)) with h | h | h
    · exact absurd h (hn e he)
    · exact ((hve _ h).elim hpey (hP.wf.no_external e)).elim
    · exact h
  have hne : Γ.g.pair y ≠ Γ.g.pair e := by
    intro h
    have h' := congrArg Γ.g.pair h
    rw [Γ.g.pair_invol, Γ.g.pair_invol] at h'
    exact hye (by rw [hP.wf.dual, h', hfe]; rfl)
  have hclosed : ∀ h, Γ.g.vtx h = v ∨ Γ.g.vtx h = w →
      Γ.g.vtx (Γ.g.pair h) = v ∨ Γ.g.vtx (Γ.g.pair h) = w := by
    rintro h (hh | hh)
    · rcases hve h hh with rfl | rfl
      exacts [.inr hyw, .inr hew]
    · have : h = Γ.g.pair y ∨ h = Γ.g.pair e := by
        rcases hwf _ hyw with h1 | h1 <;> rcases hwf _ hew with h2 | h2 <;>
          rcases hwf _ hh with h3 | h3 <;> simp_all
      left
      rcases this with rfl | rfl <;> rw [Γ.g.pair_invol] <;> assumption
  have hreach : ∀ u, Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
      Γ.g.vtx (Γ.g.pair h) = b ∧ ¬Γ.IsCutEikonal h) v u → u = v ∨ u = w := by
    intro u hu
    induction hu with
    | refl => exact .inl rfl
    | tail _ hstep ih =>
      obtain ⟨h, h1, h2, -⟩ := hstep
      subst h1 h2
      exact hclosed h ih
  rcases hreach t (hP.wilson_reach v t ht) with h | h <;> subst h <;> simp_all

/-- **[P4.g0.c]** In an order-zero PDF graph, for every parton, each line carries the loop momenta
of a target leg up to a sign. -/
theorem loopCoeff_target_like_of_mem_pdfGraphs_zero {nf : ℕ} {Γ : CutGraph nf} {b : Parton nf}
    (hΓ : Γ ∈ pdfGraphs nf b 0) (R : MomentumRouting Γ) (e : Fin Γ.g.nH) :
    ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
      (R.loopCoeff e = R.loopCoeff h ∨ R.loopCoeff e = -R.loopCoeff h) := by
  classical
  have hnV := nV_of_mem_pdfGraphs_zero hΓ
  obtain ⟨hP, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v, w, hvw, hv, hw, -, -, -⟩ := hP.ops
  obtain ⟨t, htset⟩ := Finset.card_eq_one.mp hP.one_target
  have ht : Γ.g.kind t = .target := by
    have : t ∈ Γ.verticesOfKind .target := by simp [htset]
    simpa [CutGraph.verticesOfKind] using this
  have htv : t ≠ v := by rintro rfl; simp_all
  have htw : t ≠ w := by rintro rfl; simp_all
  have hcover : ∀ u, u = t ∨ u = v ∨ u = w := by
    have h3 : ({t, v, w} : Finset (Fin Γ.g.nV)) = Finset.univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_eq_three.mpr ⟨t, v, w, htv, htw, hvw, rfl⟩]
      simp [hnV]
    intro u
    have hu := Finset.mem_univ u
    rw [← h3] at hu
    simpa using hu
  have hop : ∀ x, Γ.g.kind x = .pdfOp b → (∃ e, Γ.g.vtx e = x ∧ Γ.g.vtx (Γ.g.pair e) = t) →
      Γ.g.vtx e = x → ∃ h, Γ.g.kind (Γ.g.vtx h) = .target ∧
        (R.loopCoeff e = R.loopCoeff h ∨ R.loopCoeff e = -R.loopCoeff h) := by
    rintro x hx ⟨a, ha, hat⟩ hex
    refine ⟨Γ.g.pair a, by rw [hat, ht], ?_⟩
    obtain ⟨y, z, hy, hz, hfy, hfz, hall⟩ := pdf_op_legs hP hx
    have hyz : y ≠ z := by
      rintro rfl
      rw [hfz] at hfy
      revert hfy
      split <;> cases b <;> simp [Parton.toField, FieldKind.dual]
    have hset : Γ.g.halfEdgesAt x = {y, z} := by
      ext i
      simp only [FGraph.halfEdgesAt, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      exact ⟨hall i, by rintro (rfl | rfl) <;> assumption⟩
    have hs := R.cons_loop x
    rw [hset, Finset.sum_pair hyz] at hs
    have h1 := eq_neg_of_add_eq_zero_left hs
    rw [R.pair_loop]
    rcases hall e hex with rfl | rfl <;> rcases hall a ha with rfl | rfl <;> simp [h1]
  rcases hcover (Γ.g.vtx e) with h | h | h
  · exact ⟨e, by rw [h, ht], .inl rfl⟩
  · exact hop v hv (exists_op_leg_target hP ht hv hw hcover) h
  · exact hop w hw (exists_op_leg_target hP ht hw hv fun u => (hcover u).imp_right Or.symm) h

/-- **[P4.g0.d]** Every order-zero gluon PDF graph has value `0`, for every target, momentum
fraction, scale, `ε` and functional `D`. -/
theorem pdfGraphValue_gluon_zero_eq_zero (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf)
    {Γ : CutGraph th.nf} (hΓ : Γ ∈ pdfGraphs th.nf .gluon 0) (ξ μ : ℝ) (ε : ℂ) :
    pdfGraphValue th D ct T .gluon Γ ξ μ ε = 0 := by
  have hP : Γ.IsPDF .gluon := ((Set.Finite.mem_toFinset _).mp hΓ).1
  refine pdfGraphValue_eq_zero_of_single_line D ct T hP
    (pdfPreIntegrandD_eq_zero_of_gluonOp hP) (fun R _ j c hs => ?_) ξ μ ε
  obtain ⟨v, -, -, hv, -⟩ := hP.ops
  obtain ⟨a, -⟩ := pdf_op_legs hP hv
  exact ⟨a, loopCoeff_of_target_like a
    (fun e => .inr (.inr (loopCoeff_target_like_of_mem_pdfGraphs_zero hΓ R e))) hs⟩

/-- **[P4.g0] The tree-level gluon PDF vanishes:** the bare gluon PDF [H2.d3] at `g_s` power `0`
is `0` for every target, `ε`, scale and momentum fraction. Neither validity of the scheme nor
[H3] is needed. The value is `0` because the evaluator gives gluon-operator terms the value `0`
([GE.15], [GE.E32]); it is not a statement about the gluon content of the target. -/
theorem MSbarScheme.pdfBare_zero_gluon (ren : MSbarScheme th D) (T : TargetSubgraph th.nf)
    (μr : ℝ) (ε : ℂ) (x : ℝ) : ren.pdfBare T 0 .gluon μr ε x = 0 := by
  rw [ren.pdfBare_of_ne_two T (by decide)]
  exact Finset.sum_eq_zero fun Γ hΓ => pdfGraphValue_gluon_zero_eq_zero ren.ct T hΓ x μr ε

end DISFact
