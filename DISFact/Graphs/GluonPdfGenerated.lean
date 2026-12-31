import DISFact.Graphs.GluonPdfChains

/-! # [G.38] Local choices of the bare gluon PDF evaluator -/

namespace DISFact.GE.GluonNet

variable {nf n : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The operator and cubic alternatives before forming sections. -/
noncomputable def vertexBlocks (t : Term Γ) (H : HardSplit Γ) (K : ℝ) (l r : Fin Γ.g.nH) :=
  ((gluonOpTerms t H K l r).filterMap (pair? l r)) ::
    (((List.finRange Γ.g.nV).filter fun x => Γ.g.kind x == .ggg).map fun x =>
      (gggTermsD t H x).filterMap (cubic? (Γ := Γ)))

/-- **[G.38]** The propagator alternatives before forming sections. -/
noncomputable def lineBlocks (t : Term Γ) (H : HardSplit Γ) (η : ℝ) :=
  (innerGluonReps (Γ := Γ)).map fun h =>
    (gluonTermsD t H η h).filterMap (pair? h (Γ.g.pair h))

/-- **[G.38]** A vector supplied by a local term contains no dummy labels. -/
private def plain : End → Prop
  | .slot => True
  | .vec u => ∀ p : Equiv.Perm ℕ, u.map (Chain.Dummy.term p) = u

/-- **[G.38]** All vector endpoints of a local alternative are fixed. -/
private def clean (z : Piece n) := ∀ e ∈ z.ends, plain e.2

/-- **[G.38]** The six operator terms each give a valid local choice. -/
private theorem op_ok (t : Term Γ) (H : HardSplit Γ) (K : ℝ) (l r : Fin Γ.g.nH) :
    (gluonOpTerms t H K l r).mapM (pair? l r) =
      some ((gluonOpTerms t H K l r).filterMap (pair? l r)) ∧
    ∀ z ∈ (gluonOpTerms t H K l r).filterMap (pair? l r), clean z := by
  constructor
  · rfl
  · simp [gluonOpTerms,gluonOpExpansion,gluonOpTransverse,pair?,or_imp,forall_and,
      clean,plain,Chain.Dummy.term,Chain.Dummy.atom]

/-- **[G.38]** Cubic alternatives combine two vertex momenta. -/
private theorem cubic_ok (t : Term Γ) (H : HardSplit Γ) (x : Fin Γ.g.nV) :
    (gggTermsD t H x).mapM (cubic? (Γ := Γ)) =
      some ((gggTermsD t H x).filterMap (cubic? (Γ := Γ))) ∧
    ∀ z ∈ (gggTermsD t H x).filterMap (cubic? (Γ := Γ)), clean z := by
  unfold gggTermsD
  dsimp only
  split
  · constructor
    · rfl
    · simp [gggTermsAt,cubic?,clean,plain,vtxLine,fsmul,
        Chain.Dummy.term,Chain.Dummy.atom]
  · exact ⟨rfl,by simp⟩

/-- **[G.38]** Bare cut and uncut gluon numerators give valid choices. -/
private theorem line_ok (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (η : ℝ) (i : Fin Γ.g.nH) :
    let ts := gluonTermsD (Term.base k R) H η i
    let f := pair? i (Γ.g.pair i)
    ts.mapM f = some (ts.filterMap f) ∧ ∀ z ∈ ts.filterMap f, clean z := by
  dsimp only [gluonTermsD,Term.base]
  split <;> constructor
  all_goals first | rfl | simp [pair?,or_imp,forall_and,clean,plain,momLine,
    Chain.Dummy.term,Chain.Dummy.atom]

/-- **[G.38]** A list of total optional lookups is an ordinary map. -/
private theorem total_map {A B : Type} (f : A → Option B) (g : A → B)
    (h : ∀ i, f i = some (g i)) (xs : List A) : xs.mapM f = some (xs.map g) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.mapM_cons,h,ih]; rfl

/-- **[G.38]** No choice is dropped in forming the bare blocks. -/
theorem lorentz_generated (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (H.extra || (List.finRange Γ.g.loops).all fun i => H.dir i == 0) = true) :
    lorentzNetD (Term.base k R) H η d σ K l r =
      resolutionSum H d (pdfPorts Γ) ((pdfPorts Γ).flatMap (fixedVertex Γ))
        ((pdfPorts Γ).flatMap (targetEnd Γ fun i => spin4 (Γ.g.field i) (σ i).1))
        (vertexBlocks (Term.base k R) H K l r) (lineBlocks (Term.base k R) H η)
        (gluonPdfFermions (Term.base k R) H η d σ) := by
  rw [lorentzNetD_eq_resolutionSum]
  dsimp only
  rw [total_map _ _ (fun i => (cubic_ok (Term.base k R) H i).1),
    (op_ok (Term.base k R) H K l r).1,total_map _ _ (fun i => (line_ok k R H η i).1)]
  simp only [guard,ok,ite_true,pure_bind]
  rfl


/-- **[G.38]** Every section of clean blocks is clean. -/
private theorem section_clean {bs : List (List (Piece n))} {zs : List (Piece n)}
    (hz : zs ∈ bs.sections) (h : ∀ b ∈ bs, ∀ z ∈ b, clean z) :
    ∀ z ∈ zs, clean z := by
  replace hz := List.mem_sections.mp hz
  induction hz with
  | nil => simp
  | cons ha _ ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · exact h _ (List.mem_cons_self ..) _ ha
    · exact ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) _ hz

/-- **[G.38]** All vector endpoints in the actual bare sum are fixed,
even for resolutions in which two quark slots share a metric index. -/
theorem generated_fixed (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)
    (η : ℝ) (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (z : List (Piece Γ.g.nH) × List (Piece Γ.g.nH))
    (hz : z ∈ (vertexBlocks (Term.base k R) H K l r).sections.product
      (lineBlocks (Term.base k R) H η).sections) :
    FixedEnds (((pdfPorts Γ).flatMap (fixedVertex Γ) ++ z.1) ++
      ((pdfPorts Γ).flatMap (targetEnd Γ fun i => spin4 (Γ.g.field i) (σ i).1) ++ z.2)) := by
  obtain ⟨hv,hl⟩ := List.mem_product.mp hz
  have cv := section_clean hv (by
    intro b hb
    rcases List.mem_cons.mp hb with rfl|hm
    · exact (op_ok _ _ _ _ _).2
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
      exact (cubic_ok _ _ _).2)
  have cl := section_clean hl (by
    intro b hb
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hb
    exact (line_ok _ _ _ _ _).2)
  intro i u hu
  obtain ⟨w,hw,hm⟩ := List.mem_flatMap.mp hu
  suffices clean w from this _ hm
  simp only [List.mem_append,List.mem_flatMap] at hw
  rcases hw with (⟨j,_,hj⟩|hw)|(⟨j,_,hj⟩|hw)
  · unfold fixedVertex at hj
    dsimp only at hj
    split at hj <;> simp at hj <;> subst w <;> simp [clean,plain,Chain.Dummy.term,Chain.Dummy.atom]
  · exact cv _ hw
  · unfold targetEnd at hj
    dsimp only at hj
    split at hj <;> simp at hj
    subst w
    simp [clean,plain,Chain.Dummy.term,Chain.Dummy.atom]
  · exact cl _ hw

/-- **[G.38]** For bare graphs without closed quark walks the actual
Lorentz sum transports under matching local blocks and routed data.
No hypothesis on the resulting slots or fermion matrices is needed. -/
theorem lorentz_open (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))
    (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (k : Kin nf) (R : MomentumRouting Γ) (S : MomentumRouting (Γ.relabel v e))
    (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (H.extra || (List.finRange Γ.g.loops).all fun i => H.dir i == 0) = true)
    (ok' : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true)
    (he : J.extra = H.extra) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i)
    (hv : blocks (signature e) (vertexBlocks (Term.base k R) H K l r) =
      blocks (signature (Equiv.refl _)) (vertexBlocks (Term.base k S) J K (e l) (e r)))
    (hp : blocks (signature e) (lineBlocks (Term.base k R) H η) =
      blocks (signature (Equiv.refl _)) (lineBlocks (Term.base k S) J η)) :
    lorentzNetD (Term.base k R) H η d σ K l r =
      lorentzNetD (Term.base k S) J η d (fun i => σ (e.symm i)) K (e l) (e r) := by
  rw [lorentz_generated k R H η d σ K l r ok]
  erw [lorentz_generated k S J η d _ K (e l) (e r) ok']
  exact resolutionSum_shared v e wf hk ha k R S H J η d σ he hl hm hc
    (pdfPorts_relabel v e) (pdfFixedVertex_relabel v e) (pdfTargetEnd_relabel v e σ)
    hv hp (generated_fixed k R H η σ K l r)


variable (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** Endpoint orientation is irrelevant to relabelling a given
ordered pair of ports. This includes rejected mixed terms. -/
private theorem pair_signature (l r : Fin Γ.g.nH) (ts : List (ℂ × GEnd × GEnd)) :
    (ts.filterMap (pair? l r)).map (signature e) =
      (ts.filterMap (pair? (e l) (e r))).map (signature (Equiv.refl _)) := by
  induction ts with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨c,a,b⟩
    cases a <;> cases b <;> simp only [List.filterMap_cons,pair?,List.map_cons,ih] <;> rfl

/-- **[G.38]** The actual operator supplies matching vertex blocks
whenever there is no cubic vertex. -/
theorem vertices_no_cubic (k : Kin nf) (R : MomentumRouting Γ)
    (S : MomentumRouting (Γ.relabel v e)) (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e))
    (K : ℝ) (l r : Fin Γ.g.nH) (no3 : ∀ x, Γ.g.kind x ≠ .ggg) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i) :
    blocks (signature e) (vertexBlocks (Term.base k R) H K l r) =
      blocks (signature (Equiv.refl _)) (vertexBlocks (Term.base k S) J K (e l) (e r)) := by
  have empty {Δ : CutGraph nf} (hn : ∀ x, Δ.g.kind x ≠ .ggg) :
      ((List.finRange Δ.g.nV).filter fun x => Δ.g.kind x == .ggg) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x _
    simp [hn x]
  have no3' : ∀ x, (Γ.relabel v e).g.kind x ≠ .ggg := fun x => no3 (v.symm x)
  have op : gluonOpTerms (Term.base k S) J K (e l) (e r) =
      gluonOpTerms (Term.base k R) H K l r := by
    simp only [gluonOpTerms,hm,hc,hl]
  unfold vertexBlocks blocks
  erw [empty no3,empty no3',op]
  simp only [List.map_nil,List.map_cons]
  erw [pair_signature e]
  rfl

/-- **[G.38]** Bare gluon numerators at corresponding oriented ports agree
for both cut and uncut lines. -/
theorem gluonTerms_oriented (k : Kin nf) (R : MomentumRouting Γ)
    (S : MomentumRouting (Γ.relabel v e)) (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i)
    (i : Fin Γ.g.nH) :
    gluonTermsD (Term.base k S) J η (e i) = gluonTermsD (Term.base k R) H η i := by
  have num {Δ : CutGraph nf} (T : MomentumRouting Δ) (j : Fin Δ.g.nH) :
      (Term.base k T).gnum j = .feynman := rfl
  simp only [gluonTermsD,num,relabel_pair,relabel_vtx,relabel_side,isCut_relabel,sqD,
    momLine,hm,hc,hl]
  rfl

/-- **[G.38]** Transport propagator alternatives when the relabelling
preserves the chosen representatives up to list order. -/
theorem lines_oriented (k : Kin nf) (R : MomentumRouting Γ)
    (S : MomentumRouting (Γ.relabel v e)) (H : HardSplit Γ) (J : HardSplit (Γ.relabel v e))
    (η : ℝ) (hl : J.lsq = H.lsq)
    (hm : ∀ i, (Term.base k S).propMom (e i) J.loops = (Term.base k R).propMom i H.loops)
    (hc : ∀ i, ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k R) H.dir i)
    (hr : (innerGluonReps (Γ := Γ.relabel v e)).Perm
      ((innerGluonReps (Γ := Γ)).map e)) :
    blocks (signature e) (lineBlocks (Term.base k R) H η) =
      blocks (signature (Equiv.refl _)) (lineBlocks (Term.base k S) J η) := by
  unfold blocks lineBlocks
  apply Multiset.coe_eq_coe.mpr
  symm
  refine ((hr.map _).map _).trans ?_
  erw [List.map_map,List.map_map,List.map_map]
  apply List.Perm.of_eq
  apply List.map_congr_left
  intro i _
  dsimp only [Function.comp]
  erw [gluonTerms_oriented v e k R S H J η hl hm hc i,relabel_pair,
    pair_signature e i (Γ.g.pair i)]
  rfl


/-- **[G.38]** Only comparisons on internal gluon pairs affect the
representative convention. No other ordering restriction is needed. -/
theorem reps_oriented
    (hr : ∀ i : Fin Γ.g.nH, Γ.g.field i = .gluon →
      Γ.g.kind (Γ.g.vtx i) ≠ .target → Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target →
      (e i < e (Γ.g.pair i) ↔ i < Γ.g.pair i)) :
    (innerGluonReps (Γ := Γ.relabel v e)).Perm ((innerGluonReps (Γ := Γ)).map e) := by
  unfold innerGluonReps gluonReps
  refine (List.perm_ext_iff_of_nodup (((List.nodup_finRange _).filter _).filter _)
    ((((List.nodup_finRange _).filter _).filter _).map e.injective)).mpr fun y => ?_
  obtain ⟨i,rfl⟩ := e.surjective y
  rw [List.mem_map_of_injective e.injective]
  erw [List.mem_filter,List.mem_filter,List.mem_filter,List.mem_filter,
    relabel_pair,relabel_field,relabel_vtx,relabel_vtx,relabel_kind,relabel_kind]
  simp
  have hsize : Γ.g.nH = (Γ.relabel v e).g.nH := rfl
  specialize hr i
  grind

/-- **[G.38]** The bare Lorentz evaluator with pulled-back routing.
The relabelling may reorder all vertices and exchange arbitrary target
legs. This case keeps the orientation of each internal gluon line. -/
theorem lorentz_oriented (wf : Γ.g.WellFormed) (hk : pdfKinds Γ)
    (ha : ∀ h : Fin Γ.g.nH, h ∉ walkQuark (Γ := Γ) Γ.g.nH h)
    (no3 : ∀ x, Γ.g.kind x ≠ .ggg)
    (hr : ∀ i : Fin Γ.g.nH, Γ.g.field i = .gluon →
      Γ.g.kind (Γ.g.vtx i) ≠ .target → Γ.g.kind (Γ.g.vtx (Γ.g.pair i)) ≠ .target →
      (e i < e (Γ.g.pair i) ↔ i < Γ.g.pair i))
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (σ : Assign Γ) (K : ℝ) (l r : Fin Γ.g.nH)
    (ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true) :
    lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r =
      lorentzNetD (Term.base k S) J η d (fun i => σ (e.symm i)) K (e l) (e r) := by
  let H : HardSplit Γ := ⟨J.dir,J.loops,J.lsq,J.extra⟩
  have hm (i : Fin Γ.g.nH) :
      (Term.base k S).propMom (e i) J.loops = (Term.base k S.unrelabel).propMom i H.loops := rfl
  have hc (i : Fin Γ.g.nH) :
      ltCoeff (Term.base k S) J.dir (e i) = ltCoeff (Term.base k S.unrelabel) H.dir i := rfl
  exact lorentz_open v e wf hk ha k S.unrelabel S H J η d σ K l r ok ok rfl rfl hm hc
    (vertices_no_cubic v e k _ _ H J K l r no3 rfl hm hc)
    (lines_oriented v e k _ _ H J η rfl hm hc (reps_oriented v e hr))

end DISFact.GE.GluonNet
