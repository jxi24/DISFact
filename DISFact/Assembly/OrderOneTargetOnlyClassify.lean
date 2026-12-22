import DISFact.Assembly.OrderOneTargetOnlyClass

/-! # Classification of the target-only insertions (B90 (A))

An order-one DIS graph with a region and a target-only insertion is a labelling of [P4.h8.d5]. An
order-one PDF graph with a target-only insertion is a labelling of [P4.h8.d6], or its `qqg` vertex
is joined to an operator across the cut, or all three legs of that vertex end at the target. -/

namespace DISFact

open _root_.DISFact.GE CtGraphs

variable {nf : ℕ}

/-- **[P4.h8.s1.z26]** In the representative [P4.h8.d5], a half-edge is fixed by its vertex and
its species. -/
theorem targetOnlyDIS_vtx_field_inj (f : Fin nf) (left anti : Bool) (i j : Fin 10)
    (hv : (targetOnlyDIS f left anti).g.vtx i = (targetOnlyDIS f left anti).g.vtx j)
    (hf : (targetOnlyDIS f left anti).g.field i = (targetOnlyDIS f left anti).g.field j) :
    i = j := by
  revert hv hf
  cases left <;> cases anti <;> fin_cases i <;> fin_cases j <;>
    simp [targetOnlyDIS, FieldKind.dual]

/-- **[P4.h8.s2.z43]** In the representative [P4.h8.d6], a half-edge is fixed by its vertex and
its species. -/
theorem targetOnlyPDF_vtx_field_inj (f : Fin nf) (left anti : Bool) (i j : Fin 10)
    (hv : (targetOnlyPDF f left anti).g.vtx i = (targetOnlyPDF f left anti).g.vtx j)
    (hf : (targetOnlyPDF f left anti).g.field i = (targetOnlyPDF f left anti).g.field j) :
    i = j := by
  revert hv hf
  cases left <;> cases anti <;> fin_cases i <;> fin_cases j <;>
    simp [targetOnlyPDF, FieldKind.dual]

/-- **[P4.h8.s1.z27]** Species of the target's quark leg at the insertion, for a given side. -/
theorem exists_orientation {F : FieldKind nf} {f : Fin nf} (left : Bool)
    (hF : F = .quark f ∨ F = .antiquark f) :
    ∃ anti : Bool, F = if left == anti then .quark f else .antiquark f := by
  rcases hF with h | h
  · exact ⟨left, by simp [h]⟩
  · exact ⟨!left, by cases left <;> simp [h]⟩

/-- **[P4.h8.s1.z28]** An order-one DIS graph with target `u`, currents `r`, `r'` and a `qqg`
vertex `x` whose legs `s`, `c` end at the target and whose leg `t` ends at `r`, on the side of
`r`, is a labelling of [P4.h8.d5]. -/
theorem mem_targetOnlyDISLabellings_of_legs {Γ : CutGraph nf} (f : Fin nf) (anti : Bool)
    {u r r' x : Fin Γ.g.nV} {s t c n m m' : Fin Γ.g.nH}
    (ku : Γ.g.kind u = .target) (kr : Γ.g.kind r = .current f) (kr' : Γ.g.kind r' = .current f)
    (kx : Γ.g.kind x = .qqg f) (hsu : Γ.side u = true) (hsx : Γ.side x = Γ.side r)
    (hsr : Γ.side r' = !Γ.side r)
    (hur : u ≠ r) (hur' : u ≠ r') (hux : u ≠ x) (hrr : r ≠ r') (hrx : r ≠ x) (hrx' : r' ≠ x)
    (cover : ∀ w, w = u ∨ w = r ∨ w = r' ∨ w = x)
    (hvs : Γ.g.vtx s = x) (hvt : Γ.g.vtx t = x) (hvc : Γ.g.vtx c = x)
    (hvn : Γ.g.vtx n = r) (hvm' : Γ.g.vtx m' = r') (hvm : Γ.g.vtx m = r')
    (hps : Γ.g.vtx (Γ.g.pair s) = u) (hpt : Γ.g.vtx (Γ.g.pair t) = r)
    (hpc : Γ.g.vtx (Γ.g.pair c) = u) (hpn : Γ.g.pair n = m)
    (hpm' : Γ.g.vtx (Γ.g.pair m') = u)
    (hatu : ∀ z, Γ.g.vtx z = u → z = Γ.g.pair s ∨ z = Γ.g.pair m' ∨ z = Γ.g.pair c)
    (hatr : ∀ z, Γ.g.vtx z = r → z = Γ.g.pair t ∨ z = n)
    (hatr' : ∀ z, Γ.g.vtx z = r' → z = m ∨ z = m')
    (hatx : ∀ z, Γ.g.vtx z = x → z = s ∨ z = t ∨ z = c)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hfs : Γ.g.field s = if Γ.side r == anti then .quark f else .antiquark f)
    (hft : Γ.g.field t = (Γ.g.field s).dual) (hfc : Γ.g.field c = .gluon)
    (hfn : Γ.g.field n = (Γ.g.field s).dual) (hfm' : Γ.g.field m' = (Γ.g.field s).dual) :
    Γ ∈ CtGraphs.labellings (targetOnlyDIS f (Γ.side r) anti) := by
  classical
  have pinv := Γ.g.pair_invol
  have hpm : Γ.g.pair m = n := by rw [← hpn, pinv]
  have hfm : Γ.g.field m = Γ.g.field s := by
    rw [← hpn, hdual, hfn]; cases Γ.g.field s <;> rfl
  let V : Fin 4 → Fin Γ.g.nV := ![u, r, r', x]
  let H : Fin 10 → Fin Γ.g.nH :=
    ![Γ.g.pair s, Γ.g.pair m', Γ.g.pair c, Γ.g.pair t, n, m, m', s, t, c]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hur hij | exact hur hij.symm | exact hur' hij | exact hur' hij.symm
        | exact hux hij | exact hux hij.symm | exact hrr hij | exact hrr hij.symm
        | exact hrx hij | exact hrx hij.symm | exact hrx' hij | exact hrx' hij.symm
    · rcases cover w with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hvtx : ∀ h : Fin 10,
      Γ.g.vtx (H h) = V ((targetOnlyDIS f (Γ.side r) anti).g.vtx h) := by
    intro h
    fin_cases h <;> simp [H, V, hps, hpt, hpc, hpm', hvs, hvt, hvc, hvn, hvm, hvm']
  have hfield : ∀ h : Fin 10,
      Γ.g.field (H h) = (targetOnlyDIS f (Γ.side r) anti).g.field h := by
    intro h
    generalize Γ.side r = l at hfs ⊢
    cases l <;> cases anti <;> fin_cases h <;>
      simp [H, hdual, hfs, hft, hfc, hfn, hfm, hfm', FieldKind.dual]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => ?_, fun z => ?_⟩
    · have hv : V ((targetOnlyDIS f (Γ.side r) anti).g.vtx i) =
          V ((targetOnlyDIS f (Γ.side r) anti).g.vtx j) := by rw [← hvtx, ← hvtx, hij]
      have hf : (targetOnlyDIS f (Γ.side r) anti).g.field i =
          (targetOnlyDIS f (Γ.side r) anti).g.field j := by rw [← hfield, ← hfield, hij]
      exact targetOnlyDIS_vtx_field_inj f _ anti i j (hV.1 hv) hf
    · rcases cover (Γ.g.vtx z) with h | h | h | h
      · rcases hatu z h with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · rcases hatr z h with rfl | rfl
        exacts [⟨3, rfl⟩, ⟨4, rfl⟩]
      · rcases hatr' z h with rfl | rfl
        exacts [⟨5, rfl⟩, ⟨6, rfl⟩]
      · rcases hatx z h with rfl | rfl | rfl
        exacts [⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
  exact CtGraphs.mem_labellings_of_bijective V H hV hH hvtx
    (fun v => by fin_cases v <;> simp [V, ku, kr, kr', kx])
    (fun h => by fin_cases h <;> simp [H, pinv _, hpn, hpm])
    hfield
    (fun v => by fin_cases v <;> simp [V, hsu, hsx, hsr])

/-- **[P4.h8.s2.z44]** An order-one PDF graph with target `u`, operators `r`, `r'` joined by the
Wilson line and a `qqg` vertex `x` whose legs `s`, `c` end at the target and whose leg `t` ends at
`r`, on the side of `r`, is a labelling of [P4.h8.d6]. -/
theorem mem_targetOnlyPDFLabellings_of_legs {Γ : CutGraph nf} (f : Fin nf) (anti : Bool)
    {u r r' x : Fin Γ.g.nV} {s t c e y' e' : Fin Γ.g.nH}
    (ku : Γ.g.kind u = .target) (kr : Γ.g.kind r = .pdfOp (orderOneParton f anti))
    (kr' : Γ.g.kind r' = .pdfOp (orderOneParton f anti))
    (kx : Γ.g.kind x = .qqg f) (hsu : Γ.side u = true) (hsx : Γ.side x = Γ.side r)
    (hsr : Γ.side r' = !Γ.side r)
    (hur : u ≠ r) (hur' : u ≠ r') (hux : u ≠ x) (hrr : r ≠ r') (hrx : r ≠ x) (hrx' : r' ≠ x)
    (cover : ∀ w, w = u ∨ w = r ∨ w = r' ∨ w = x)
    (hvs : Γ.g.vtx s = x) (hvt : Γ.g.vtx t = x) (hvc : Γ.g.vtx c = x)
    (hve : Γ.g.vtx e = r) (hvy' : Γ.g.vtx y' = r') (hve' : Γ.g.vtx e' = r')
    (hps : Γ.g.vtx (Γ.g.pair s) = u) (hpt : Γ.g.vtx (Γ.g.pair t) = r)
    (hpc : Γ.g.vtx (Γ.g.pair c) = u) (hpe : Γ.g.pair e = e')
    (hpy' : Γ.g.vtx (Γ.g.pair y') = u)
    (hatu : ∀ z, Γ.g.vtx z = u → z = Γ.g.pair s ∨ z = Γ.g.pair y' ∨ z = Γ.g.pair c)
    (hatr : ∀ z, Γ.g.vtx z = r → z = Γ.g.pair t ∨ z = e)
    (hatr' : ∀ z, Γ.g.vtx z = r' → z = y' ∨ z = e')
    (hatx : ∀ z, Γ.g.vtx z = x → z = s ∨ z = t ∨ z = c)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hfs : Γ.g.field s = if Γ.side r == anti then .quark f else .antiquark f)
    (hft : Γ.g.field t = (Γ.g.field s).dual) (hfc : Γ.g.field c = .gluon)
    (hfe : Γ.g.field e = .eikonal) (hfy' : Γ.g.field y' = (Γ.g.field s).dual) :
    Γ ∈ CtGraphs.labellings (targetOnlyPDF f (Γ.side r) anti) := by
  classical
  have pinv := Γ.g.pair_invol
  have hpe' : Γ.g.pair e' = e := by rw [← hpe, pinv]
  have hfe' : Γ.g.field e' = .eikonal := by rw [← hpe, hdual, hfe]; rfl
  let V : Fin 4 → Fin Γ.g.nV := ![u, r, r', x]
  let H : Fin 10 → Fin Γ.g.nH :=
    ![Γ.g.pair s, Γ.g.pair y', Γ.g.pair c, Γ.g.pair t, e, y', e', s, t, c]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hur hij | exact hur hij.symm | exact hur' hij | exact hur' hij.symm
        | exact hux hij | exact hux hij.symm | exact hrr hij | exact hrr hij.symm
        | exact hrx hij | exact hrx hij.symm | exact hrx' hij | exact hrx' hij.symm
    · rcases cover w with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  have hvtx : ∀ h : Fin 10,
      Γ.g.vtx (H h) = V ((targetOnlyPDF f (Γ.side r) anti).g.vtx h) := by
    intro h
    fin_cases h <;> simp [H, V, hps, hpt, hpc, hpy', hvs, hvt, hvc, hve, hve', hvy']
  have hfield : ∀ h : Fin 10,
      Γ.g.field (H h) = (targetOnlyPDF f (Γ.side r) anti).g.field h := by
    intro h
    generalize Γ.side r = l at hfs ⊢
    cases l <;> cases anti <;> fin_cases h <;>
      simp [H, hdual, hfs, hft, hfc, hfe, hfe', hfy', FieldKind.dual]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => ?_, fun z => ?_⟩
    · have hv : V ((targetOnlyPDF f (Γ.side r) anti).g.vtx i) =
          V ((targetOnlyPDF f (Γ.side r) anti).g.vtx j) := by rw [← hvtx, ← hvtx, hij]
      have hf : (targetOnlyPDF f (Γ.side r) anti).g.field i =
          (targetOnlyPDF f (Γ.side r) anti).g.field j := by rw [← hfield, ← hfield, hij]
      exact targetOnlyPDF_vtx_field_inj f _ anti i j (hV.1 hv) hf
    · rcases cover (Γ.g.vtx z) with h | h | h | h
      · rcases hatu z h with rfl | rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
      · rcases hatr z h with rfl | rfl
        exacts [⟨3, rfl⟩, ⟨4, rfl⟩]
      · rcases hatr' z h with rfl | rfl
        exacts [⟨5, rfl⟩, ⟨6, rfl⟩]
      · rcases hatx z h with rfl | rfl | rfl
        exacts [⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
  exact CtGraphs.mem_labellings_of_bijective V H hV hH hvtx
    (fun v => by fin_cases v <;> simp [V, ku, kr, kr', kx, orderOneParton])
    (fun h => by fin_cases h <;> simp [H, pinv _, hpe, hpe'])
    hfield
    (fun v => by fin_cases v <;> simp [V, hsu, hsx, hsr])

/-- **[P4.h8.s1.z29]** The three legs of the insertion vertex: gluon `c` and quark-like `s` at the
target, and the remaining quark-like leg `t`. -/
theorem targetOnly_legs {Γ : CutGraph nf} (hwf : Γ.g.WellFormed)
    (hI : IsTargetOnlyInsertion Γ) :
    ∃ x f s t c, Γ.g.kind x = .qqg f ∧ Γ.g.vtx s = x ∧ Γ.g.vtx t = x ∧ Γ.g.vtx c = x ∧
      Γ.g.kind (Γ.g.vtx (Γ.g.pair s)) = .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) = .target ∧
      Γ.g.field c = .gluon ∧ (Γ.g.field s = .quark f ∨ Γ.g.field s = .antiquark f) ∧
      Γ.g.field t = (Γ.g.field s).dual ∧ ∀ z, Γ.g.vtx z = x → z = s ∨ z = t ∨ z = c := by
  obtain ⟨c, s, hsc, ⟨f, kx⟩, hfc, hqs, hcu, hsu⟩ := hI
  obtain ⟨a, b, c', hva, hvb, hvc, hfa, hfb, hfc', hat⟩ := orderOne_qqg_legs hwf kx
  have hcc : c = c' := by
    rcases hat c rfl with h | h | h
    · rw [h, hfa] at hfc; cases hfc
    · rw [h, hfb] at hfc; cases hfc
    · exact h
  subst hcc
  rcases hat s hsc with h | h | h
  · subst h
    exact ⟨_, f, s, b, c, kx, hsc, hvb, rfl, hsu, hcu, hfc, .inl hfa, by rw [hfa, hfb]; rfl, hat⟩
  · subst h
    exact ⟨_, f, s, a, c, kx, hsc, hva, rfl, hsu, hcu, hfc, .inr hfb, by rw [hfa, hfb]; rfl,
      fun z hz => by rcases hat z hz with e | e | e <;> simp [e]⟩
  · rw [h, hfc] at hqs; exact hqs.elim

/-- **[P4.h8.s1.z30] Classification of the DIS target-only insertions.** An order-one DIS graph with
a region and a target-only insertion [P4.h8.s1.z1] is a labelling of a representative [P4.h8.d5].
The third leg of the `qqg` vertex ends at a current `r`; the other current `r'` lies between `r` and
the target ([RG.5] `target_one_quark` excludes a second quark line on `r'` alone); `target_cut` puts
the `qqg` vertex on the side of `r`. -/
theorem exists_mem_targetOnlyDISLabellings {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 1)
    (R : Region Γ) (hI : IsTargetOnlyInsertion Γ) :
    ∃ f left anti, Γ ∈ CtGraphs.labellings (targetOnlyDIS f left anti) := by
  classical
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hD, h1⟩ := hΓ
  have pinv := Γ.g.pair_invol
  have hne := hD.wf.no_external
  have hdual := hD.wf.dual
  have dd (F : FieldKind nf) : F.dual.dual = F := by cases F <;> rfl
  have cl : ∀ {z w}, Γ.g.pair z = w → Γ.g.vtx z = Γ.g.vtx (Γ.g.pair w) := by
    rintro z w rfl; rw [pinv]
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have ht (w : Fin Γ.g.nV) : Γ.g.kind w = .target ↔ w = u := by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut := (ht u).2 rfl
  have hus := hD.target_side u hut
  obtain ⟨x, f', s, t, c, kx, hvs, hvt, hvc, hsu, hcu, hfc, hfs, hft, hatx⟩ :=
    targetOnly_legs hD.wf hI
  rw [ht] at hsu hcu
  have hx1 : 1 ≤ (Γ.g.kind x).gPower := by rw [kx]; simp [VertexKind.gPower]
  obtain ⟨f, g, p, q, hpq, hp, hq, sdp, sdq, hcurr⟩ := hD.currents
  have hcurrent {v : Fin Γ.g.nV} {j : Fin nf}
      (hv : (Γ.g.kind v).photonFlavor = some j) : Γ.g.kind v = .current j := by
    rcases orderOne_vertex_kind hD h1 v with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h <;>
      first
      | (simp [h, VertexKind.photonFlavor] at hv; done)
      | simpa [h, VertexKind.photonFlavor] using hv
  have kp := hcurrent hp
  have kq := hcurrent hq
  have hux : u ≠ x := by rintro rfl; rw [hut] at kx; cases kx
  have hpx : p ≠ x := by rintro rfl; rw [kp] at kx; cases kx
  have hqx : q ≠ x := by rintro rfl; rw [kq] at kx; cases kx
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have cover (w : Fin Γ.g.nV) : w = u ∨ w = p ∨ w = q ∨ w = x := by
    rcases orderOne_vertex_kind hD h1 w with h | ⟨k, h⟩ | ⟨k, h⟩ | h | h
    · exact .inl ((ht w).1 h)
    · exact .inr ((hcurr w k (by rw [h]; rfl)).imp id .inl)
    · right; right; right
      by_contra hw
      have := two_le_gPower_of_ne hw (by simp [h, VertexKind.gPower]) hx1
      omega
    · exact absurd h (orderOne_not_ggg_ghost hD h1 w).1
    · exact absurd h (orderOne_not_ggg_ghost hD h1 w).2
  -- the main case, `r` the current at the end of `t`
  have key : ∀ (r r' : Fin Γ.g.nV) (j j' : Fin nf), Γ.g.kind r = .current j →
      Γ.g.kind r' = .current j' → r ≠ r' → u ≠ r → u ≠ r' → r ≠ x → r' ≠ x →
      Γ.side r' = !Γ.side r → (∀ w, w = u ∨ w = r ∨ w = r' ∨ w = x) →
      Γ.g.vtx (Γ.g.pair t) = r →
      ∃ f left anti, Γ ∈ CtGraphs.labellings (targetOnlyDIS f left anti) := by
    intro r r' j j' kr kr' hrr hur hur' hrx hrx' hsr cov hpt
    obtain ⟨n, hvn, hnt, hfn, hatr, hfl⟩ := orderOne_current_partner hD.wf kr _ hpt
    have hjf : f' = j := by
      rcases hfs with h | h <;> rcases hfl with h' | h' <;>
        rw [hdual, hft, h] at h' <;> simp [FieldKind.dual] at h' <;> exact h'
    subst hjf
    -- the leg `n` of `r` ends at `r'`
    have hpn : Γ.g.vtx (Γ.g.pair n) = r' := by
      rcases cov (Γ.g.vtx (Γ.g.pair n)) with h | h | h | h
      · exfalso
        obtain ⟨y₁, y₂, hvy₁, hvy₂, hfy₁, hfy₂, haty⟩ := orderOne_current_legs hD.wf kr'
        have hy : ∀ y, Γ.g.vtx y = r' →
            Γ.g.vtx (Γ.g.pair y) = u ∨ Γ.g.vtx (Γ.g.pair y) = r' := by
          intro y hyv
          rcases cov (Γ.g.vtx (Γ.g.pair y)) with h' | h' | h' | h'
          · exact .inl h'
          · rcases hatr _ h' with e | e
            · have := cl e; rw [pinv, hyv, hvt] at this; exact absurd this hrx'
            · have := cl e; rw [hyv, h] at this; exact absurd this.symm hur'
          · exact .inr h'
          · rcases hatx _ h' with e | e | e
            · have := cl e; rw [hyv, hsu] at this; exact absurd this.symm hur'
            · have := cl e; rw [hyv, hpt] at this; exact absurd this.symm hrr
            · have := cl e; rw [hyv, hcu] at this; exact absurd this.symm hur'
        by_cases hloop : Γ.g.vtx (Γ.g.pair y₁) = r'
        · -- `r'` alone is closed, against connectedness
          have e₁ : Γ.g.pair y₁ = y₂ :=
            (haty _ hloop).resolve_left (hne y₁)
          have hcl : ∀ y, Γ.g.vtx y = r' → Γ.g.vtx (Γ.g.pair y) = r' := by
            intro y hyv
            rcases haty y hyv with e | e <;> rw [e]
            · exact hloop
            · rw [← e₁, pinv, hvy₁]
          have hstay : ∀ w, Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧
              Γ.g.vtx (Γ.g.pair h) = b) r' w → w = r' := by
            intro w hw
            induction hw with
            | refl => rfl
            | tail _ hs ih =>
              obtain ⟨h, hh, hp⟩ := hs
              rw [← hp]; exact hcl h (hh.trans ih)
          exact hur' (hstay u (hD.wf.connected r' u))
        · have hu₁ : Γ.g.vtx (Γ.g.pair y₁) = u := (hy y₁ hvy₁).resolve_right hloop
          have hu₂ : Γ.g.vtx (Γ.g.pair y₂) = u := by
            rcases hy y₂ hvy₂ with h | h
            · exact h
            · rcases haty _ h with e | e
              · exact absurd (by rw [← e, pinv, hvy₂]) hloop
              · exact absurd e (hne y₂)
          have hm : ∀ y, Γ.g.vtx y = r' → Γ.g.vtx (Γ.g.pair y) = u →
              Γ.g.pair y ∈ Γ.targetLegs (Γ.side r') := by
            intro y hyv hyu
            simp [CutGraph.targetLegs, hyu, hut, pinv y, hyv]
          have e := R.2.target_one_quark _ _ (hm y₁ hvy₁ hu₁) _ (hm y₂ hvy₂ hu₂)
            (by rw [hdual, hfy₁]; exact trivial) (by rw [hdual, hfy₂]; exact trivial)
          have e' := congrArg Γ.g.pair e
          rw [pinv, pinv] at e'
          rw [e', hfy₂] at hfy₁
          cases hfy₁
      · rcases hatr _ h with e | e
        · have := cl e; rw [pinv, hvn, hvt] at this; exact absurd this hrx
        · exact absurd e (hne n)
      · exact h
      · rcases hatx _ h with e | e | e
        · have := cl e; rw [hvn, hsu] at this; exact absurd this.symm hur
        · exact absurd (by rw [← e, pinv]) hnt
        · have := cl e; rw [hvn, hcu] at this; exact absurd this.symm hur
    obtain ⟨m', hvm', hmm, hfm', hatr', hfl'⟩ := orderOne_current_partner hD.wf kr' _ hpn
    have hfn' : Γ.g.field n = (Γ.g.field s).dual := by rw [hfn, hdual, hft, dd]
    have hfmm : Γ.g.field m' = (Γ.g.field s).dual := by rw [hfm', hdual, hfn', dd]
    have hjj : f' = j' := by
      rcases hfs with h | h <;> rcases hfl' with h' | h' <;>
        rw [hdual, hfn', h] at h' <;> simp [FieldKind.dual] at h' <;> exact h'
    subst hjj
    have hpm' : Γ.g.vtx (Γ.g.pair m') = u := by
      rcases cov (Γ.g.vtx (Γ.g.pair m')) with h | h | h | h
      · exact h
      · rcases hatr _ h with e | e
        · have := cl e; rw [pinv, hvm', hvt] at this; exact absurd this hrx'
        · exact absurd (by rw [← e, pinv]) hmm
      · rcases hatr' _ h with e | e
        · have := cl e; rw [pinv, hvm', hvn] at this; exact absurd this.symm hrr
        · exact absurd e (hne m')
      · rcases hatx _ h with e | e | e
        · have := cl e; rw [hvm', hsu] at this; exact absurd this.symm hur'
        · have := cl e; rw [hvm', hpt] at this; exact absurd this.symm hrr
        · have := cl e; rw [hvm', hcu] at this; exact absurd this.symm hur'
    have hatu : ∀ z, Γ.g.vtx z = u →
        z = Γ.g.pair s ∨ z = Γ.g.pair m' ∨ z = Γ.g.pair c := by
      intro z hz
      have hnu := hD.wf.no_target_selfloop z (by rw [hz]; exact hut)
      rcases cov (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h
      · exact absurd ((ht _).2 h) hnu
      · rcases hatr _ h with e | e
        · have := cl e; rw [pinv, hz, hvt] at this; exact absurd this hux
        · have := cl e; rw [hz, hpn] at this; exact absurd this hur'
      · rcases hatr' _ h with e | e
        · have := cl e; rw [pinv, hz, hvn] at this; exact absurd this hur
        · exact .inr (.inl (by rw [← e, pinv]))
      · rcases hatx _ h with e | e | e
        · exact .inl (by rw [← e, pinv])
        · have := cl e; rw [hz, hpt] at this; exact absurd this hur
        · exact .inr (.inr (by rw [← e, pinv]))
    have hsx : Γ.side x = Γ.side r := by
      by_contra hs
      have hxr' : Γ.side x = Γ.side r' := by
        rw [hsr]; revert hs; cases Γ.side x <;> cases Γ.side r <;> simp
      obtain ⟨z, hz, hsz⟩ := hD.target_cut u hut (!Γ.side x)
      rcases hatu z hz with e | e | e <;> rw [e, pinv] at hsz
      · rw [hvs] at hsz; revert hsz; cases Γ.side x <;> simp
      · rw [hvm', ← hxr'] at hsz; revert hsz; cases Γ.side x <;> simp
      · rw [hvc] at hsz; revert hsz; cases Γ.side x <;> simp
    obtain ⟨anti, ha⟩ := exists_orientation (Γ.side r) hfs
    exact ⟨f', Γ.side r, anti, mem_targetOnlyDISLabellings_of_legs f' anti
      (ku := hut) (kr := kr) (kr' := kr') (kx := kx) (hsu := hus) (hsx := hsx) (hsr := hsr)
      (hur := hur) (hur' := hur') (hux := hux) (hrr := hrr) (hrx := hrx) (hrx' := hrx')
      (cover := cov) (hvs := hvs) (hvt := hvt) (hvc := hvc) (hvn := hvn) (hvm' := hvm')
      (hvm := hpn) (hps := hsu) (hpt := hpt) (hpc := hcu) (hpn := rfl) (hpm' := hpm')
      (hatu := hatu) (hatr := hatr) (hatr' := hatr') (hatx := hatx) (hdual := hdual)
      (hfs := ha) (hft := hft) (hfc := hfc) (hfn := hfn') (hfm' := hfmm)⟩
  rcases cover (Γ.g.vtx (Γ.g.pair t)) with h | h | h | h
  · exfalso
    apply orderOne_false_of_closed hD (x := x) (by rw [kx]; simp) (by rw [kx]; rfl)
    intro z hz
    rcases hatx z hz with e | e | e <;> rw [e]
    · exact .inl ((ht _).2 hsu)
    · exact .inl ((ht _).2 h)
    · exact .inl ((ht _).2 hcu)
  · exact key p q f g kp kq hpq hup huq hpx hqx (by rw [sdp, sdq]; rfl) cover h
  · exact key q p g f kq kp hpq.symm huq hup hqx hpx (by rw [sdp, sdq]; rfl)
      (fun w => by rcases cover w with e | e | e | e <;> simp [e]) h
  · exfalso
    rcases hatx _ h with e | e | e
    · have := cl e; rw [hvt, hsu] at this; exact hux this.symm
    · exact hne t e
    · have := cl e; rw [hvt, hcu] at this; exact hux this.symm

/-- **[P4.h8.s2.z45]** The `qqg` vertex is joined to an operator by a cut quark line. -/
def HasCutOperatorLine (Γ : CutGraph nf) : Prop :=
  ∃ t a, (∃ f, Γ.g.kind (Γ.g.vtx t) = .qqg f) ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair t)) = .pdfOp a ∧
    Γ.IsCut t

/-- **[P4.h8.s2.z46]** All legs of the `qqg` vertex end at the target (a target self-interaction;
[G.20] `photon_reach` excludes it on the DIS side). -/
def HasTargetSelfVertex (Γ : CutGraph nf) : Prop :=
  ∃ x f, Γ.g.kind x = .qqg f ∧ ∀ z, Γ.g.vtx z = x → Γ.g.kind (Γ.g.vtx (Γ.g.pair z)) = .target

/-- **[P4.h8.s2.z47] Classification of the PDF target-only insertions.** An order-one quark or
antiquark PDF graph with a target-only insertion is a labelling of [P4.h8.d6], or its `qqg` vertex
is joined to an operator across the cut [P4.h8.s2.z45], or that vertex hangs on the target alone
[P4.h8.s2.z46]. -/
theorem targetOnlyPDF_classify (f : Fin nf) (anti : Bool) {Γ : CutGraph nf}
    (hΓ : Γ ∈ pdfGraphs nf (orderOneParton f anti) 1) (hI : IsTargetOnlyInsertion Γ) :
    (∃ left, Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti)) ∨ HasCutOperatorLine Γ ∨
      HasTargetSelfVertex Γ := by
  classical
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hP, h1⟩ := hΓ
  obtain ⟨X⟩ := exists_orderOnePdfData f anti hP h1
  have pinv := Γ.g.pair_invol
  have hne := hP.wf.no_external
  have hdual := hP.wf.dual
  have dd (F : FieldKind nf) : F.dual.dual = F := by cases F <;> rfl
  have cl : ∀ {z w}, Γ.g.pair z = w → Γ.g.vtx z = Γ.g.vtx (Γ.g.pair w) := by
    rintro z w rfl; rw [pinv]
  obtain ⟨x, f', s, t, c, kx, hvs, hvt, hvc, hsu, hcu, hfc, hfs, hft, hatx⟩ :=
    targetOnly_legs hP.wf hI
  have hxX : x = X.x := by
    rcases X.cover x with h | h | h | h
    · rw [h, (X.ht _).2 rfl] at kx; cases kx
    · rw [h, X.kp] at kx; cases kx
    · rw [h, X.kq] at kx; cases kx
    · exact h
  subst hxX
  have hut := (X.ht X.u).2 rfl
  have hus := hP.target_side X.u hut
  rw [X.ht] at hsu hcu
  have hee := X.pair_ep hP (by rw [kx]; simp)
  have hee' : Γ.g.pair X.eq = X.ep := by rw [← hee, pinv]
  obtain ⟨hpy, hqy⟩ := X.pair_y hP
  have hfpt : CutGraph.isQuarkLike (Γ.g.field (Γ.g.pair t)) := by
    rw [hdual, hft, dd]; rcases hfs with h | h <;> rw [h] <;> trivial
  obtain ⟨v₁, v₂, -, kv₁, kv₂, sv₁, sv₂, hops⟩ := hP.ops
  have hsides : Γ.side X.q = !Γ.side X.p := by
    have h1 := hops X.p _ X.kp
    have h2 := hops X.q _ X.kq
    have h3 := X.hpq
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) h3
    · rw [h1, h2, sv₁, sv₂]; rfl
    · rw [h1, h2, sv₁, sv₂]; rfl
    · exact absurd (h1.trans h2.symm) h3
  have key : ∀ (r r' : Fin Γ.g.nV) (y e y' e' : Fin Γ.g.nH),
      Γ.g.kind r = .pdfOp (orderOneParton f anti) → Γ.g.kind r' = .pdfOp (orderOneParton f anti) →
      r ≠ r' → X.u ≠ r → X.u ≠ r' → r ≠ X.x → r' ≠ X.x → Γ.side r' = (!Γ.side r) →
      (∀ w, w = X.u ∨ w = r ∨ w = r' ∨ w = X.x) →
      Γ.g.vtx y = r → Γ.g.vtx e = r → Γ.g.vtx y' = r' → Γ.g.vtx e' = r' →
      Γ.g.field e = .eikonal → Γ.g.field e' = .eikonal → CutGraph.isQuarkLike (Γ.g.field y') →
      (∀ z, Γ.g.vtx z = r → z = y ∨ z = e) → (∀ z, Γ.g.vtx z = r' → z = y' ∨ z = e') →
      Γ.g.pair e = e' →
      (Γ.g.vtx (Γ.g.pair y') = X.u ∨ Γ.g.pair y' = y ∨ Γ.g.vtx (Γ.g.pair y') = X.x) →
      Γ.g.vtx (Γ.g.pair t) = r →
      (∃ left, Γ ∈ CtGraphs.labellings (targetOnlyPDF f left anti)) ∨ HasCutOperatorLine Γ := by
    intro r r' y e y' e' kr kr' hrr hur hur' hrx hrx' hsr cov hvy hve hvy' hve' hfe hfe' hqy'
      hatr hatr' hpe hpy' hpt
    by_cases hsx : Γ.side X.x = Γ.side r
    swap
    · refine .inr ⟨t, _, ⟨f', by rw [hvt, kx]⟩, by rw [hpt]; exact kr, ?_, ?_, ?_⟩
      · rw [hvt, kx]; simp
      · rw [hpt, kr]; simp
      · rw [hvt, hpt]; exact hsx
    left
    have hyt : Γ.g.pair t = y := by
      rcases hatr _ hpt with h | h
      · exact h
      · rw [h, hfe] at hfpt; exact hfpt.elim
    have hyu : Γ.g.vtx (Γ.g.pair y') = X.u := by
      rcases hpy' with h | h | h
      · exact h
      · have := cl h; rw [← hyt, pinv, hvy', hvt] at this; exact absurd this hrx'
      · rcases hatx _ h with e₀ | e₀ | e₀
        · have := cl e₀; rw [hvy', hsu] at this; exact absurd this.symm hur'
        · have := cl e₀; rw [hvy', hpt] at this; exact absurd this.symm hrr
        · have := cl e₀; rw [hvy', hcu] at this; exact absurd this.symm hur'
    have hey : y' ≠ e' := by rintro rfl; rw [hfe'] at hqy'; exact hqy'
    have hatu : ∀ z, Γ.g.vtx z = X.u →
        z = Γ.g.pair s ∨ z = Γ.g.pair y' ∨ z = Γ.g.pair c := by
      intro z hz
      have hnu := hP.wf.no_target_selfloop z (by rw [hz]; exact hut)
      rcases cov (Γ.g.vtx (Γ.g.pair z)) with h | h | h | h
      · exact absurd ((X.ht _).2 h) hnu
      · rcases hatr _ h with e₀ | e₀
        · have := cl e₀; rw [← hyt, pinv, hz, hvt] at this; exact absurd this X.hxu.symm
        · have := cl e₀; rw [hz, hpe, hve'] at this; exact absurd this hur'
      · rcases hatr' _ h with e₀ | e₀
        · exact .inr (.inl (by rw [← e₀, pinv]))
        · have := cl e₀; rw [hz, ← hpe, pinv, hve] at this; exact absurd this hur
      · rcases hatx _ h with e₀ | e₀ | e₀
        · exact .inl (by rw [← e₀, pinv])
        · have := cl e₀; rw [hz, hpt] at this; exact absurd this hur
        · exact .inr (.inr (by rw [← e₀, pinv]))
    -- species from the operator orientation
    have hoy := hP.op_orient y (by rw [hvy]; exact kr) (by
      rw [← hyt]; intro h; rw [h] at hfpt; exact hfpt)
    have hoy' := hP.op_orient y' (by rw [hvy']; exact kr') (by
      intro h; rw [h] at hqy'; exact hqy')
    rw [hvy, ← hyt, hdual, hft, dd] at hoy
    rw [hvy', hsr] at hoy'
    have hff : f' = f := by
      rcases hfs with h | h <;> rw [h] at hoy <;> revert hoy <;>
        cases Γ.side r <;> cases anti <;> simp [orderOneParton, Parton.toField, FieldKind.dual]
    subst hff
    refine ⟨Γ.side r, mem_targetOnlyPDFLabellings_of_legs f' anti (e := e) (e' := e') (y' := y')
      (ku := hut) (kr := kr) (kr' := kr') (kx := kx) (hsu := hus) (hsx := hsx) (hsr := hsr)
      (hur := hur) (hur' := hur') (hux := X.hxu.symm) (hrr := hrr) (hrx := hrx) (hrx' := hrx')
      (cover := cov) (hvs := hvs) (hvt := hvt) (hvc := hvc) (hve := hve) (hvy' := hvy')
      (hve' := hve') (hps := hsu) (hpt := hpt) (hpc := hcu) (hpe := hpe) (hpy' := hyu)
      (hatu := hatu) (hatr := by rw [hyt]; exact hatr) (hatr' := hatr') (hatx := hatx)
      (hdual := hdual) (hfs := ?_) (hft := hft) (hfc := hfc) (hfe := hfe) (hfy' := ?_)⟩
    · rw [hoy]; cases Γ.side r <;> cases anti <;>
        simp [orderOneParton, Parton.toField, FieldKind.dual]
    · rw [hoy, hoy']; cases Γ.side r <;> cases anti <;>
        simp [orderOneParton, Parton.toField, FieldKind.dual]
  rcases X.cover (Γ.g.vtx (Γ.g.pair t)) with h | h | h | h
  · refine .inr (.inr ⟨X.x, f', kx, fun z hz => ?_⟩)
    rcases hatx z hz with e | e | e <;> rw [e, X.ht] <;> assumption
  · exact (key X.p X.q X.yp X.ep X.yq X.eq X.kp X.kq X.hpq X.hup X.huq X.hxp.symm X.hxq.symm
      hsides X.cover X.hyp X.hep X.hyq X.heq X.fep X.feq X.fyq X.atp X.atq hee hqy h).imp id .inl
  · exact (key X.q X.p X.yq X.eq X.yp X.ep X.kq X.kp X.hpq.symm X.huq X.hup X.hxq.symm X.hxp.symm
      (by rw [hsides]; cases Γ.side X.p <;> rfl)
      (fun w => by rcases X.cover w with e | e | e | e <;> simp [e])
      X.hyq X.heq X.hyp X.hep X.feq X.fep X.fyp X.atq X.atp hee' hpy h).imp id .inl
  · exfalso
    rcases hatx _ h with e | e | e
    · have := cl e; rw [hvt, hsu] at this; exact X.hxu this
    · exact hne t e
    · have := cl e; rw [hvt, hcu] at this; exact X.hxu this

end DISFact
