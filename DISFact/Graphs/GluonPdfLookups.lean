import DISFact.Graphs.GluonPdfSegments
import DISFact.Graphs.QuarkReturns

/-! # [G.38] Relabelling the sign and the distinguished vertices -/
namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}
  (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** The lower bound on the chosen start is automatic on a
returning walk, since every step returns to the very same port. -/
private theorem stationary (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ)
    (power : Γ.g.gPower ≤ 2) (i : Fin Γ.g.nH) (hi : i ∈ walkQuark (Γ := Γ) Γ.g.nH i)
    (n : ℕ) (j : Fin Γ.g.nH) (hj : j ∈ walkQuark (Γ := Γ) n i) : j = i := by
  have h := GluonCycles.self_return pdf hk power i hi
  induction n with
  | zero => simp [walkQuark] at hj
  | succ n ih =>
    simp only [walkQuark,h,List.mem_cons] at hj
    exact hj.elim id ih

/-- **[G.38]** The number of uncut quark cycles and the return
corrections to the sign agree under relabelling. -/
theorem gluon_sign_relabel (pdf : Γ.IsPDF .gluon) (hk : pdfKinds Γ) (power : Γ.g.gPower ≤ 2) :
    closedFermionLoops (Γ := Γ.relabel v e) = closedFermionLoops (Γ := Γ) := by
  apply closedFermionLoops_relabel_of_uncut
  unfold uncutFermionLoops
  refine Eq.trans (List.Perm.length_eq (l₂ := List.map e _) ?_) (List.length_map ..)
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _)
    (((List.nodup_finRange _).filter _).map e.injective)).mpr fun y => ?_
  obtain ⟨i,rfl⟩ := e.surjective y
  erw [List.mem_map_of_injective e.injective,List.mem_filter,List.mem_filter,relabel_field,
    relabel_vtx,relabel_kind,walkQuark_relabel v e pdf.wf]
  simp only [List.mem_finRange,true_and,Bool.and_eq_true,List.all_eq_true,
    List.contains_iff_mem,decide_eq_true_eq]
  erw [List.contains_iff_mem,List.mem_map_of_injective e.injective,List.all_eq_true]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun _ => and_congr_right fun hi => ?_
  constructor
  · intro h j hj
    have hj' := h (e j) (List.mem_map_of_mem hj)
    erw [isCut_relabel] at hj'
    exact ⟨le_of_eq (stationary pdf hk power i hi _ j hj).symm,hj'.2⟩
  · intro h y hy
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hy
    erw [isCut_relabel]
    exact ⟨le_of_eq (congrArg e (stationary pdf hk power i hi _ j hj).symm),(h j hj).2⟩

/-- **[G.38]** The original target lookup and the transported one pick
the unique target, independent of the two vertex enumeration orders. -/
theorem gluon_target_relabel (pdf : Γ.IsPDF .gluon) {w : Fin Γ.g.nV}
    (hw : Γ.g.kind w = .target) :
    (List.finRange Γ.g.nV).find? (fun x => Γ.g.kind x == .target) = some w ∧
    (List.finRange (Γ.relabel v e).g.nV).find? (fun x =>
      (Γ.relabel v e).g.kind x == .target) = some (v w) := by
  obtain ⟨t,ht⟩ := Finset.card_eq_one.mp pdf.one_target
  have eq (x) (hx : Γ.g.kind x = .target) : x = t := by
    have hm : x ∈ Γ.verticesOfKind .target := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hx⟩
    rwa [ht,Finset.mem_singleton] at hm
  constructor
  · apply find?_eq_some_of_unique (List.mem_finRange _) (by simp [hw])
    exact fun x _ h => (eq x (beq_iff_eq.mp h)).trans (eq w hw).symm
  · apply find?_eq_some_of_unique (List.mem_finRange _) (by erw [relabel_kind,hw]; simp)
    intro y _ h
    obtain ⟨x,rfl⟩ := v.surjective y
    erw [relabel_kind] at h
    exact congrArg v ((eq x (beq_iff_eq.mp h)).trans (eq w hw).symm)

/-- **[G.38]** Each side has one distinguished gluon endpoint. -/
theorem gluon_end_relabel (pdf : Γ.IsPDF .gluon) (b : Bool) :
    ∃ i, Γ.g.kind (Γ.g.vtx i) = .pdfOp .gluon ∧ gluonPdfEnd Γ b = some i ∧
      gluonPdfEnd (Γ.relabel v e) b = some (e i) := by
  obtain ⟨p,q,_,hp,hq,sp,sq,hu⟩ := pdf.ops
  obtain ⟨x,hx,sx,uniq⟩ : ∃ x, Γ.g.kind x = .pdfOp .gluon ∧ Γ.side x = b ∧
      ∀ y, Γ.g.kind y = .pdfOp .gluon → Γ.side y = b → y = x := by
    cases b
    · refine ⟨q,hq,sq,?_⟩
      intro y hy sy
      exact (hu y _ hy).resolve_left (by intro h; rw [h,sp] at sy; contradiction)
    · refine ⟨p,hp,sp,?_⟩
      intro y hy sy
      exact (hu y _ hy).resolve_right (by intro h; rw [h,sq] at sy; contradiction)
  have one : ((Γ.g.halfEdgesAt x).val.map Γ.g.field).count .gluon = 1 :=
    by simp [gluon_pdf_slots pdf.wf hx]
  obtain ⟨i,hi⟩ := List.length_eq_one_iff.mp ((pdf_slot_count (Γ := Γ) x .gluon).trans one)
  have hv : Γ.g.vtx i = x := by
    have hm : i ∈ (hList Γ x).filter (fun h => Γ.g.field h = .gluon) := by simp [hi]
    simp [hList] at hm
    exact hm.2
  have find : findField Γ x .gluon 0 = some i := by unfold findField; rw [hi]; rfl
  refine ⟨i,by rw [hv,hx],?_,?_⟩
  · unfold gluonPdfEnd
    rw [find?_eq_some_of_unique (x := x) (p := fun y =>
      Γ.side y == b && Γ.g.kind y == .pdfOp .gluon) (List.mem_finRange _) (by simp [sx,hx])
      (by intro y _ h; simp at h; exact uniq y h.2 h.1)]
    exact find
  · unfold gluonPdfEnd
    erw [find?_eq_some_of_unique (x := v x) (p := fun y =>
      (Γ.relabel v e).side y == b && (Γ.relabel v e).g.kind y == .pdfOp .gluon)
      (List.mem_finRange _) (by erw [relabel_side,relabel_kind]; simp [sx,hx]) (by
        intro z _ h
        obtain ⟨y,rfl⟩ := v.surjective z
        erw [relabel_side,relabel_kind] at h
        simp at h
        exact congrArg v (uniq y h.2 h.1))]
    exact (pdf_slot_unique v e x _ one).trans (by rw [find]; rfl)

/-- **[G.38]** The vertex-kind guard is invariant even on rejected inputs. -/
private theorem kinds_iff : pdfKinds (Γ.relabel v e) ↔ pdfKinds Γ := by
  constructor
  · intro h x
    have hx := h (v x)
    erw [relabel_kind] at hx
    cases hh : Γ.g.kind x <;> rw [hh] at hx <;> exact hx
  · intro h y
    obtain ⟨x,rfl⟩ := v.surjective y
    erw [relabel_kind]
    have hx := h x
    cases hh : Γ.g.kind x <;> rw [hh] at hx <;> exact hx

/-- **[G.38]** Lift assignment transport through the Wilson denominators,
loop sign, factorials, endpoint lookups and all evaluator guards. -/
theorem gluonPre_of_sum (pdf : Γ.IsPDF .gluon)
    (k : Kin nf) (S : MomentumRouting (Γ.relabel v e))
    (J : HardSplit (Γ.relabel v e)) (η : ℝ) (d : ℂ)
    (w : Fin Γ.g.nV) (hw : Γ.g.kind w = .target)
    (hsum : ∀ (_hk : pdfKinds Γ) (_power : Γ.g.gPower ≤ 2) (_kg : k.gaugeParam = 1)
    (K : ℝ) (l r : Fin Γ.g.nH)
    (_hl : Γ.g.kind (Γ.g.vtx l) = .pdfOp .gluon)
    (_hright : Γ.g.kind (Γ.g.vtx r) = .pdfOp .gluon)
    (_ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all fun i => J.dir i == 0) = true),
    (gluonPdfSum (Γ.relabel v e) fun τ =>
      (lorentzNetD (Term.base k S) J η d τ K (e l) (e r)).map fun L =>
        gluonColorD τ (e l) (e r) * targetFactor (Term.base k S) τ J.loops (v w) * L) =
    (gluonPdfSum Γ fun σ =>
      (lorentzNetD (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d σ K l r).map fun L =>
        gluonColorD σ l r * targetFactor (Term.base k S.unrelabel) σ J.loops w * L)) :
    gluonOpPre (Term.base k S) J η d =
      gluonOpPre (Term.base k S.unrelabel) ⟨J.dir,J.loops,J.lsq,J.extra⟩ η d := by
  obtain ⟨l,hl,el,el'⟩ := gluon_end_relabel v e pdf true
  obtain ⟨r,hr,er,er'⟩ := gluon_end_relabel v e pdf false
  obtain ⟨ft,ft'⟩ := gluon_target_relabel v e pdf hw
  have pk {Δ : CutGraph nf} (R : MomentumRouting Δ) : (Term.base k R).kin = k := rfl
  unfold gluonOpPre
  simp only [pk,Term.factorTerm_base]
  erw [el',er',ft',el,er,ft]
  cases k.pdf with
  | none => rfl
  | some val =>
    rcases val with ⟨a,ξ⟩
    cases a <;> try rfl
    dsimp only
    have guard : (k.gaugeParam = 1 ∧ (Γ.relabel v e).g.gPower ≤ 2 ∧
        (J.extra = true ∨ ∀ j, J.dir j = 0) ∧ pdfKinds (Γ.relabel v e)) ↔
        (k.gaugeParam = 1 ∧ Γ.g.gPower ≤ 2 ∧
        (J.extra = true ∨ ∀ j, J.dir j = 0) ∧ pdfKinds Γ) := by
      rw [CutGraph.gPower_relabel,kinds_iff]
    by_cases h : k.gaugeParam = 1 ∧ Γ.g.gPower ≤ 2 ∧
        (J.extra = true ∨ ∀ j, J.dir j = 0) ∧ pdfKinds Γ
    · erw [ite_eq_left (guard.mpr h),ite_eq_left h]
      obtain ⟨kg,power,splitH,hk⟩ := h
      have ok : (J.extra || (List.finRange (Γ.relabel v e).g.loops).all
          fun i => J.dir i == 0) = true := by
        simpa [List.all_eq_true] using splitH
      erw [gluon_sign_relabel v e pdf hk power,gluon_eikLines_relabel v e pdf,
        hsum hk power kg (ξ * k.T.Pplus) l r hl hr ok]
      rfl
    · erw [ite_eq_right (mt guard.mp h),ite_eq_right h]

end DISFact.GE
