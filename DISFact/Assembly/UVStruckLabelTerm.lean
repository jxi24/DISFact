import DISFact.Assembly.UVStruckLabelRes
import DISFact.Assembly.UVStruckRoute

/-!
# [R.15a.3.p3.s72]–[R.15a.3.p3.s79] The value of a struck-line graph in every labelling (B95)

`struckUVValueD` [R.15a.d1r] transports along a relabelling: the residue rules of [GE.E27s] are chosen by the graph, so they
commute with the pull-back ([R.15a.3.p3.s73]), and the pre-integrand transports by [R.15a.3.p3.s70], [R.15a.3.p3.s71].
`StruckLab` [R.15a.3.p3.s77] lists what is used of a graph; one argument covers all virtual cuts.
-/

namespace DISFact

open CtGraphs GE MeasureTheory Filter
open scoped Topology

section Transport

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)} {f : Fin nf}
  {T p q x y v : Fin Γ.g.nV} {a b c g l r z w hi ho hg : Fin Γ.g.nH}

/-- **[R.15a.3.p3.s72]** The legs of a quark-gluon vertex in the relabelled graph. -/
theorem vertexLegs_relabel (V : VertexLegs Γ v f hi ho hg) :
    VertexLegs (Γ.relabel σV σH) (σV v) f (σH hi) (σH ho) (σH hg) where
  kind := (relabel_kind Γ σV σH v).trans V.kind
  vi := (relabel_vtx Γ σV σH hi).trans (congrArg σV V.vi)
  vo := (relabel_vtx Γ σV σH ho).trans (congrArg σV V.vo)
  vg := (relabel_vtx Γ σV σH hg).trans (congrArg σV V.vg)
  fi := (relabel_field Γ σV σH hi).trans V.fi
  fo := (relabel_field Γ σV σH ho).trans V.fo
  fg := (relabel_field Γ σV σH hg).trans V.fg
  uniq h h' := by
    obtain ⟨h, rfl⟩ := σH.surjective h
    obtain ⟨h', rfl⟩ := σH.surjective h'
    rw [relabel_vtx, relabel_vtx, relabel_field, relabel_field]
    exact fun e1 e2 e3 => congrArg σH (V.uniq h h' (σV.injective e1) (σV.injective e2) e3)

/-- **[R.15a.3.p3.s72]** A relabelled struck-line graph is a struck-line graph [P5.V.d2]. -/
theorem struckGraph_relabel (S : StruckGraph Γ f T p q x y a b c g l r) :
    StruckGraph (Γ.relabel σV σH) f (σV T) (σV p) (σV q) (σV x) (σV y) (σH a) (σH b) (σH c) (σH g) (σH l) (σH r) := by
  have P : ∀ h, (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := relabel_pair Γ σV σH
  have V : ∀ h, (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := relabel_vtx Γ σV σH
  have F : ∀ h, (Γ.relabel σV σH).g.field (σH h) = Γ.g.field h := relabel_field Γ σV σH
  have K : ∀ u, (Γ.relabel σV σH).g.kind (σV u) = Γ.g.kind u := relabel_kind Γ σV σH
  have L := S.legs
  exact
  { legs :=
      { wf := CutGraph.wellFormed_relabel L.wf σV σH
        hpq := σV.injective.ne L.hpq
        Vp := by rw [P]; exact vertexLegs_relabel L.Vp
        Vq := by rw [P, P]; exact vertexLegs_relabel L.Vq
        fa := (F a).trans L.fa
        ap := by rw [V]; exact σV.injective.ne L.ap
        aq := by rw [V]; exact σV.injective.ne L.aq
        cp := by rw [P, V]; exact σV.injective.ne L.cp
        cq := by rw [P, V]; exact σV.injective.ne L.cq
        ka := by rw [V, K]; exact L.ka
        kc := by rw [P, V, K]; exact L.kc }
    nodup := (List.nodup_map_iff σV.injective).2 S.nodup
    cover := fun u => by
      obtain ⟨u, rfl⟩ := σV.surjective u
      exact (S.cover u).imp (congrArg σV) (.imp (congrArg σV) (.imp (congrArg σV) (.imp (congrArg σV) (congrArg σV))))
    uniq := fun h h' => by
      obtain ⟨h, rfl⟩ := σH.surjective h
      obtain ⟨h', rfl⟩ := σH.surjective h'
      rw [V, V, F, F]
      exact fun e1 e2 => congrArg σH (S.uniq h h' (σV.injective e1) e2)
    lines := fun h => by
      obtain ⟨h, rfl⟩ := σH.surjective h
      rw [P]
      have k : ∀ h', (h' = a ∨ h' = b ∨ h' = c ∨ h' = g ∨ h' = l ∨ h' = r) → σH h' = σH a ∨ σH h' = σH b ∨ σH h' = σH c ∨
          σH h' = σH g ∨ σH h' = σH l ∨ σH h' = σH r := fun h' =>
        .imp (congrArg σH) (.imp (congrArg σH) (.imp (congrArg σH) (.imp (congrArg σH) (.imp (congrArg σH) (congrArg σH)))))
      exact (S.lines h).imp (k h) (k (Γ.g.pair h))
    kT := (K T).trans S.kT
    kx := (K x).trans S.kx
    ky := (K y).trans S.ky
    ax := (V a).trans (congrArg σV S.ax)
    cy := by rw [P, V, S.cy]
    fl := (F l).trans S.fl
    lT := (V l).trans (congrArg σV S.lT)
    lx := by rw [P, V, S.lx]
    fr := (F r).trans S.fr
    ry := (V r).trans (congrArg σV S.ry)
    rT := by rw [P, V, S.rT] }

/-- **[R.15a.3.p3.s73]** The residue term [GE.E27s] on a `StruckBasis`, for any struck-line graph. -/
theorem struckSE_of_basis (S : StruckGraph Γ f T p q x y a b c g l r) (hg : Γ.g.gPower = 2)
    (hzw : (z = c ∧ w = a) ∨ (z = a ∧ w = c)) (cz : Canon.isCut Γ z = true) (cw : Canon.isCut Γ w = false)
    (cb : Canon.isCut Γ b = false) (t : Term Γ) {o u : Fin Γ.g.loops} (B : StruckBasis t.route a g u o) :
    struckSE t = some (t.withRes (struckRules z w b g)) := by
  obtain ⟨h1, h2, h3, h4⟩ := S.coeffs t.route
  refine struckSE_struck S t hg hzw cz cw cb h4.symm (funext fun j => (h3 j).symm) fun h => ?_
  have e1 := h1 u
  have e2 := h3 u
  have e3 := congrFun h u
  have e4 := B.ag
  rcases B.gg with e | e <;> omega

/-- **[R.15a.3.p3.s73] The residue term commutes with the pull-back.** -/
theorem struckSE_unrelabel (S : StruckGraph Γ f T p q x y a b c g l r) (hg : Γ.g.gPower = 2)
    (hzw : (z = c ∧ w = a) ∨ (z = a ∧ w = c)) (cz : Canon.isCut Γ z = true) (cw : Canon.isCut Γ w = false)
    (cb : Canon.isCut Γ b = false) (t : Term (Γ.relabel σV σH)) {o u : Fin Γ.g.loops}
    (B : StruckBasis t.unrelabel.route a g u o) :
    ∃ t', struckSE t = some t' ∧ (∃ ρ, t' = t.withRes ρ) ∧ struckSE t.unrelabel = some t'.unrelabel := by
  have B' : StruckBasis (Γ := Γ.relabel σV σH) t.route (σH a) (σH g) u o := ⟨B.two, B.ne, B.gg, B.gt, B.ag, B.at'⟩
  refine ⟨_, struckSE_of_basis (struckGraph_relabel S) ((CutGraph.gPower_relabel Γ σV σH).trans hg)
    (hzw.imp (fun h => ⟨congrArg σH h.1, congrArg σH h.2⟩) fun h => ⟨congrArg σH h.1, congrArg σH h.2⟩)
    ((isCut_relabel Γ σV σH z).trans cz) ((isCut_relabel Γ σV σH w).trans cw) ((isCut_relabel Γ σV σH b).trans cb) t B',
    ⟨_, rfl⟩, ?_⟩
  refine (struckSE_of_basis S hg hzw cz cw cb t.unrelabel B).trans (congrArg some ?_)
  have gen : ∀ {n m : ℕ} (s : Fin n → Fin m) (_ : Function.Injective s) {X : Type} (A B C D : X) (h z w b : Fin n),
      (if s h = s z then A else if s h = s w then B else if s h = s b then C else D) =
        if h = z then A else if h = w then B else if h = b then C else D := by
    intro n m s hs X A B C D h z w b
    simp only [hs.eq_iff]
  have hr : struckRules z w b g = fun h => (struckRules (Γ := Γ.relabel σV σH) (σH z) (σH w) (σH b) (σH g) (σH h)).map
      LineRes.unrelabel := by
    funext h
    have e : struckRules (Γ := Γ.relabel σV σH) (σH z) (σH w) (σH b) (σH g) (σH h) = if h = z then some .cut
        else if h = w then some .prop else if h = b then some (.num (σH g)) else none :=
      gen (m := (Γ.relabel σV σH).g.nH) σH σH.injective _ _ _ _ h z w b
    rw [e]
    unfold struckRules
    split_ifs <;> simp [LineRes.unrelabel]
  exact congrArg t.unrelabel.withRes hr

end Transport

variable {th : QCDTheory}

/-- **[R.15a.3.p3.s74] The UV value of a term with a residue term transports** (as [R.15a.3.p2.v56], on-shell insertions). -/
theorem termUVValueD_unrelabel_struck (D : DimReg) {Γ : CutGraph th.nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} (t : Term (Γ.relabel σV σH)) {c : Fin Γ.g.nH} (hc : cutReps (Γ := Γ) = [c])
    (hct : hasCt (Γ := Γ) = false) (hpdf : t.pdfCt = none) (hkin : t.kin.pdf = none)
    (hins : onShellInsertion t.unrelabel = true) {t' : Term (Γ.relabel σV σH)} (h1 : struckSE t = some t')
    (h3 : struckSE t.unrelabel = some t'.unrelabel)
    (hpre : ∀ (u : Fin Γ.g.loops) (L : FullLoop Γ) (lsq η : ℝ) (d : ℂ),
      preIntegrandD t' ⟨Pi.single u 1, L, lsq, true⟩ η d = preIntegrandD t'.unrelabel ⟨Pi.single u 1, L, lsq, true⟩ η d) :
    termUVValueD D t.unrelabel = termUVValueD D t := by
  have g1 : (t.pdfCt.isSome || t.kin.pdf.isSome || hasCt (Γ := Γ.relabel σV σH)) = false := by
    rw [hasCt_relabel, hct, hpdf, hkin]; rfl
  have g2 : (t.unrelabel.pdfCt.isSome || t.unrelabel.kin.pdf.isSome || hasCt (Γ := Γ)) = false := by
    rw [show t.unrelabel.pdfCt = none from congrArg (Option.map PdfCt.unrelabel) hpdf,
      show t.unrelabel.kin.pdf = none from hkin, hct]; rfl
  have g3 : onShellInsertion t = true := (onShellInsertion_unrelabel_term t).trans hins
  funext ε
  have e1 : termUVValueD D t ε = struckUVValueD D t ε := by
    unfold termUVValueD; rw [g1, g3]; rfl
  have e2 : termUVValueD D t.unrelabel ε = struckUVValueD D t.unrelabel ε := by
    unfold termUVValueD; rw [g2, hins]; rfl
  refine e2.trans (Eq.trans ?_ e1.symm)
  unfold struckUVValueD
  rw [h1, h3]
  dsimp only
  refine if_congr Iff.rfl rfl (congrArg _ (congrArg₂ (· * ·) (congrArg₂ (· * ·) (ctCoeff_unrelabel t' ε).symm
    (couplingFactor_relabel t'.kin.μ ε).symm) ?_))
  rw [show t'.unrelabel.uvSub = t'.uvSub.map UVSub.unrelabel from rfl, List.map_map]
  exact congrArg List.sum (List.map_congr_left fun u _ => (uvSubValueD_unrelabel D t' hc u.loop (hpre u.loop) ε).symm)

/-- **[R.15a.3.p3.s75]** With one region the remainder is `Γ − T₀Γ`; on an on-shell insertion both values are
[R.15a.d1r]. -/
theorem remainderUVValueDAt_eq_two (D : DimReg) (ct : CounterTerms th.nf) (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf}
    {R₀ : Region Γ} (hall : ∀ R, R = R₀) {p₀ : PairProj Γ}
    (h₀ : ∀ t : Term Γ, approxTerm R₀.A t = Finsupp.single (pairRegionTerm p₀ R₀.A t) 1) (hhas : hasCt (Γ := Γ) = false)
    (hon : ∀ t : Term Γ, onShellInsertion t = true) (i : StructFn) (x Q μr : ℝ) (R : MomentumRouting Γ) (ε : ℂ) :
    let b : Term Γ := { Term.base (disKin th ct T i x Q μr) R with uvSub := uvSubsOf R }
    remainderUVValueDAt D th ct T Γ i x Q μr R ε = struckUVValueD D b ε - struckUVValueD D (pairRegionTerm p₀ R₀.A b) ε := by
  intro b
  have e : ∀ t : Term Γ, t.pdfCt = none → t.kin.pdf = none → termUVValueD D t ε = struckUVValueD D t ε := fun t h1 h2 => by
    unfold termUVValueD
    rw [h1, h2, hhas, hon t]; rfl
  rw [← e b rfl rfl, ← e (pairRegionTerm p₀ R₀.A b) rfl rfl, remainderUVValueDAt,
    Subtraction.remainder_eq_of_isTop _ _ (R := R₀) (fun R => (hall R).le),
    Subtraction.beforeRegion_eq_of_isMin _ _ (fun R _ => (hall R).ge)]
  simp only [LinearMap.toAddMonoidHom_coe, approx_single, one_smul, h₀, map_sub, Finsupp.linearCombination_single,
    Pi.sub_apply]
  rfl

end DISFact
