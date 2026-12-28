import DISFact.Graphs.TreePdfCollins
import DISFact.Assembly.AssemblyBorn
import DISFact.Assembly.PartonicTwoLoop

/-!
# [P4.h14.g] The tree PDF of a parton in itself is `δ(1 − z)`

`partonicPDFTreeWeight a = 1` for a quark or an antiquark: the order-zero PDF graphs that pass the partonic leg test
[G.37/G.38] are the `3! 6!` labellings of the tree graph [GE.27], each with the weight `1/(3! 6!)`.
-/

namespace DISFact.HardKernel

open _root_.DISFact.GE
open private pdfOp_halfEdges mem_pdfTreeLabellings_of_bijective from DISFact.Graphs.TreePdfCollins

variable {nf : ℕ}

/-- **[P4.h14.g1]** An order-zero PDF graph with the target legs of the parton `b` is a labelling of the tree graph.
The leg test excludes Wilson lines ending on the target; the rest is as in [GE.E33ac]. -/
theorem mem_pdfTreeLabellings_of_legs {Γ : CutGraph nf} {b : Parton nf} (hΓ : Γ ∈ pdfGraphs nf b 0)
    (hl : partonicTreeLegs Γ b) : Γ ∈ pdfTreeLabellings b := by
  classical
  have hnV := nV_of_mem_pdfGraphs_zero hΓ
  obtain ⟨hP, -⟩ := (Set.Finite.mem_toFinset _).mp hΓ
  obtain ⟨v, w, hvw, hv, hw, hvs, hws, -⟩ := hP.ops
  obtain ⟨t, htset⟩ := Finset.card_eq_one.mp hP.one_target
  have htuniq (u : Fin Γ.g.nV) : Γ.g.kind u = .target ↔ u = t := by
    calc
      Γ.g.kind u = .target ↔ u ∈ Γ.verticesOfKind .target := by simp [CutGraph.verticesOfKind]
      _ ↔ u = t := by simp [htset]
  have ht := (htuniq t).2 rfl
  have htv : t ≠ v := by rintro rfl; simp_all
  have htw : t ≠ w := by rintro rfl; simp_all
  let V : Fin 3 → Fin Γ.g.nV := ![t, v, w]
  have hVi : Function.Injective V := by
    apply List.nodup_ofFn.mp
    change [t, v, w].Nodup
    simp [htv, htw, hvw]
  have hV : Function.Bijective V :=
    (Fintype.bijective_iff_injective_and_card V).2 ⟨hVi, by simp [hnV]⟩
  have cover (u : Fin Γ.g.nV) : u = t ∨ u = v ∨ u = w := by
    obtain ⟨i, rfl⟩ := hV.surjective u
    fin_cases i <;> simp [V]
  obtain ⟨p, e, hve, hp, he⟩ := pdfOp_halfEdges hP hv
  obtain ⟨q, f, hwf, hq, hf⟩ := pdfOp_halfEdges hP hw
  have mem_v (h : Fin Γ.g.nH) : Γ.g.vtx h = v ↔ h = p ∨ h = e := by
    rw [← show h ∈ Γ.g.halfEdgesAt v ↔ Γ.g.vtx h = v from by simp [FGraph.halfEdgesAt], hve]
    simp
  have mem_w (h : Fin Γ.g.nH) : Γ.g.vtx h = w ↔ h = q ∨ h = f := by
    rw [← show h ∈ Γ.g.halfEdgesAt w ↔ Γ.g.vtx h = w from by simp [FGraph.halfEdgesAt], hwf]
    simp
  have vp := (mem_v p).2 (Or.inl rfl)
  have ve := (mem_v e).2 (Or.inr rfl)
  have wq := (mem_w q).2 (Or.inl rfl)
  have wf := (mem_w f).2 (Or.inr rfl)
  have pp := hP.op_orient p (by rw [vp, hv]) hp
  have qq := hP.op_orient q (by rw [wq, hw]) hq
  simp only [vp, hvs, ite_true] at pp
  simp only [wq, hws, Bool.false_eq_true, ite_false] at qq
  have pair_eik (h : Fin Γ.g.nH) : Γ.g.field (Γ.g.pair h) = .eikonal ↔
      Γ.g.field h = .eikonal := by
    rw [hP.wf.dual]
    cases Γ.g.field h <;> simp [FieldKind.dual]
  have partners {h a a' c c' : Fin Γ.g.nH} {u u' : Fin Γ.g.nV}
      (hu : Γ.g.vtx (Γ.g.pair h) = u ↔ Γ.g.pair h = a ∨ Γ.g.pair h = a')
      (hu' : Γ.g.vtx (Γ.g.pair h) = u' ↔ Γ.g.pair h = c ∨ Γ.g.pair h = c')
      (hc : Γ.g.pair h ≠ a) (hc' : Γ.g.pair h ≠ a') (hd : Γ.g.pair h ≠ c')
      (hcov : Γ.g.vtx (Γ.g.pair h) = t ∨ Γ.g.vtx (Γ.g.pair h) = u ∨
        Γ.g.vtx (Γ.g.pair h) = u') :
      Γ.g.vtx (Γ.g.pair h) = t ∨ Γ.g.pair h = c := by
    rcases hcov with ht' | hu0 | hu0
    · exact Or.inl ht'
    · exact ((hu.mp hu0).elim hc hc').elim
    · exact Or.inr ((hu'.mp hu0).resolve_right hd)
  have flip (u : Fin Γ.g.nV) : u = t ∨ u = w ∨ u = v := by
    exact (cover u).imp_right or_comm.mp
  have eCase : Γ.g.vtx (Γ.g.pair e) = t ∨ Γ.g.pair e = f :=
    partners (mem_v _) (or_comm.trans (mem_w _).symm).symm
      (fun h => hp (h ▸ (pair_eik e).2 he)) (hP.wf.no_external e)
      (fun h => hq (h ▸ (pair_eik e).2 he)) (cover _)
  have fCase : Γ.g.vtx (Γ.g.pair f) = t ∨ Γ.g.pair f = e :=
    partners (mem_w _) (or_comm.trans (mem_v _).symm).symm
      (fun h => hq (h ▸ (pair_eik f).2 hf)) (hP.wf.no_external f)
      (fun h => hp (h ▸ (pair_eik f).2 hf)) (flip _)
  have hpCase : Γ.g.vtx (Γ.g.pair p) = t ∨ Γ.g.pair p = q :=
    partners (mem_v _) (mem_w _) (hP.wf.no_external p)
      (fun h => hp ((pair_eik p).1 (h.symm ▸ he)))
      (fun h => hp ((pair_eik p).1 (h.symm ▸ hf))) (cover _)
  have hqCase : Γ.g.vtx (Γ.g.pair q) = t ∨ Γ.g.pair q = p :=
    partners (mem_w _) (mem_v _) (hP.wf.no_external q)
      (fun h => hq ((pair_eik q).1 (h.symm ▸ hf)))
      (fun h => hq ((pair_eik q).1 (h.symm ▸ he))) (flip _)
  have pair_inj : Function.Injective Γ.g.pair :=
    Function.Involutive.injective Γ.g.pair_invol
  have noEik (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = t) : Γ.g.field h ≠ .eikonal := by
    intro h0
    have hm : (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h))) ∈
        ({(b.toField, true), (b.toField.dual, false)} : Multiset (FieldKind nf × Bool)) := by
      rw [← show _ = _ from hl]
      refine Multiset.mem_coe.2 (List.mem_map.2 ⟨h, List.mem_filter.2 ⟨List.mem_finRange h, ?_⟩, rfl⟩)
      rw [hh, ht]
      rfl
    rw [h0] at hm
    cases b <;> simp [Parton.toField, FieldKind.dual] at hm
  have hef : Γ.g.pair e = f := eCase.resolve_left fun h => noEik _ h ((pair_eik e).2 he)
  have hfe : Γ.g.pair f = e := by rw [← hef, Γ.g.pair_invol]
  have hpq : Γ.g.pair p ≠ q := by
    intro hpq
    have hqp : Γ.g.pair q = p := by rw [← hpq, Γ.g.pair_invol]
    have closed (h : Fin Γ.g.nH) (hh : Γ.g.vtx h ≠ t) :
        Γ.g.vtx (Γ.g.pair h) ≠ t := by
      rcases (cover _).resolve_left hh with hu | hu
      · rcases (mem_v h).1 hu with rfl | rfl
        · simpa [hpq, wq] using htw.symm
        · simpa [hef, wf] using htw.symm
      · rcases (mem_w h).1 hu with rfl | rfl
        · simpa [hqp, vp] using htv.symm
        · simpa [hfe, ve] using htv.symm
    have never {u} (path : Relation.ReflTransGen
        (fun a b => ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v u) : u ≠ t := by
      induction path with
      | refl => exact htv.symm
      | tail _ step ih =>
        obtain ⟨h, rfl, rfl⟩ := step
        exact closed h ih
    exact never (hP.wf.connected v t) rfl
  have pt := hpCase.resolve_right hpq
  have qt := hqCase.resolve_right (fun h => hpq (by rw [← h, Γ.g.pair_invol]))
  have targetLeg (h : Fin Γ.g.nH) (hh : Γ.g.vtx h = t) :
      h = Γ.g.pair p ∨ h = Γ.g.pair q := by
    have hn := hP.wf.no_target_selfloop h ((congrArg Γ.g.kind hh).trans ht)
    rcases (cover (Γ.g.vtx (Γ.g.pair h))).resolve_left
        (fun h' => hn ((congrArg Γ.g.kind h').trans ht)) with hv' | hw'
    · rcases (mem_v _).1 hv' with hp' | he'
      · exact Or.inl (by rw [← hp', Γ.g.pair_invol])
      · exact False.elim (htw (hh.symm.trans (by rw [← Γ.g.pair_invol h, he', hef, wf])))
    · rcases (mem_w _).1 hw' with hq' | hf'
      · exact Or.inr (by rw [← hq', Γ.g.pair_invol])
      · exact False.elim (htv (hh.symm.trans (by rw [← Γ.g.pair_invol h, hf', hfe, ve])))
  -- List the actual half-edges in the order of the canonical tree.
  let H : Fin 6 → Fin Γ.g.nH := ![Γ.g.pair p, Γ.g.pair q, p, e, q, f]
  have p_ne_q : p ≠ q := fun h => hvw (vp.symm.trans (h ▸ wq))
  have pair_ne : Γ.g.pair p ≠ Γ.g.pair q := fun h =>
    p_ne_q (pair_inj h)
  have hHi : Function.Injective H := by
    apply List.nodup_ofFn.mp
    change [Γ.g.pair p, Γ.g.pair q, p, e, q, f].Nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true]
    have hp_ne_e : p ≠ e := fun h => hp (h ▸ he)
    have hq_ne_f : q ≠ f := fun h => hq (h ▸ hf)
    grind only
  have hHs : Function.Surjective H := by
    intro h
    rcases cover (Γ.g.vtx h) with ht' | hv' | hw'
    · rcases targetLeg h ht' with rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
    · rcases (mem_v _).1 hv' with rfl | rfl
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    · rcases (mem_w _).1 hw' with rfl | rfl
      · exact ⟨4, rfl⟩
      · exact ⟨5, rfl⟩
  have pfield : Γ.g.field (Γ.g.pair p) = b.toField := by
    rw [hP.wf.dual, pp]
    cases b <;> rfl
  have qfield : Γ.g.field (Γ.g.pair q) = b.toField.dual := by rw [hP.wf.dual, qq]
  refine mem_pdfTreeLabellings_of_bijective V H hV ⟨hHi, hHs⟩ ?_ ?_ ?_ ?_ ?_
  · intro i
    fin_cases i <;> first | exact pt | exact qt | exact vp | exact ve | exact wq | exact wf
  · intro i
    fin_cases i <;> first | exact ht | exact hv | exact hw
  · intro i
    fin_cases i <;> first | exact Γ.g.pair_invol _ | exact hef | exact hfe | rfl
  · intro i
    fin_cases i <;> first | exact pfield | exact qfield | exact pp | exact he | exact qq | exact hf
  · intro i
    fin_cases i <;> first | exact hP.target_side t ht | exact hvs | exact hws

/-- **[P4.h14.g2]** The tree weight [A.1c] of a quark or an antiquark is `1`. -/
theorem partonicPDFTreeWeight_eq_one (b : Parton nf) (hb : b ≠ .gluon) : partonicPDFTreeWeight b = 1 := by
  classical
  have hF : ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero 3) (by exact_mod_cast Nat.factorial_ne_zero 6)
  have hval : ∀ Γ ∈ pdfTreeLabellings b, (PartonicEval.pdfTree b b Γ 1).delta =
      1 / ((Nat.factorial 3 : ℂ) * (Nat.factorial 6 : ℂ)) := by
    intro Γ hΓ
    have hP := ((Set.Finite.mem_toFinset _).mp (pdfTreeLabellings_subset_pdfGraphs_zero b hΓ)).1
    obtain ⟨⟨σV, σH⟩, -, rfl⟩ := Finset.mem_image.mp hΓ
    have hl : partonicTreeLegs ((GE.pdfTree b).relabel σV σH) b := by
      have h0 : partonicTreeLegs (GE.pdfTree b) b := by rfl
      exact (partonicTreeLegs_relabel (Γ := GE.pdfTree b) b σV σH).2 h0
    unfold PartonicEval.pdfTree
    rw [ite_eq_left ⟨rfl, hP, hl⟩]
    simp only [partonicTreeDelta, Complex.ofReal_one, div_one]
    rfl
  unfold partonicPDFTreeWeight
  rw [← Finset.sum_subset (pdfTreeLabellings_subset_pdfGraphs_zero b), Finset.sum_congr rfl hval, Finset.sum_const,
    card_pdfTreeLabellings, nsmul_eq_mul, Nat.cast_mul]
  · exact mul_one_div_cancel hF
  · intro Γ hΓ hn
    unfold PartonicEval.pdfTree
    rw [ite_eq_right fun h => hn (mem_pdfTreeLabellings_of_legs hΓ h.2.2)]
    rfl

end DISFact.HardKernel
