import DISFact.Assembly.UVCancelCatEars
import DISFact.Assembly.CtClassifyLegs

/-!
# [R.15a.3.E.h2h] Classification of the order-two counterterm graphs failing `Keep`

Without [R.15a.3.keep] the target of an order-two `ctCurrent`/`ctQuark` graph has at least three
legs, two of them on one side ([R.15a.3.E.h2h1]). Every non-target vertex is bivalent
([R.15a.3.p2h.h13]), so two legs into the same vertex close an "ear" ([R.15a.3.E.h2h2]), and
the other photon vertex then also carries two target legs ([R.15a.3.E.h2h3]). For a `ctCurrent`
counterterm this identifies the graph as a two-flavor cat's ears ([R.15a.3.E.h2h4]); for a
`ctQuark` counterterm, `photon_reach` puts it on a chain target–`v`–photon vertex–target next to
an ear ([R.15a.3.E.h2h5]), one of the eight quark families ([R.15a.3.E.h2h6]). Plan in
`NOTES/blockers/B67.md`, "E.h2 lemma plan, corrected".
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2h1] Three target legs without `Keep`:** if a DIS graph fails
[R.15a.3.keep], its target `u` has two distinct legs into one side `s` of the cut and (by
`target_cut`) a leg into the other side. -/
theorem three_legs_of_not_keep {Γ : CutGraph nf} (hD : Γ.IsDIS) (hk : ¬ Keep Γ)
    (u : Fin Γ.g.nV) (hut : Γ.g.kind u = .target) :
    ∃ s a₁ a₂ a₃, a₁ ≠ a₂ ∧ Γ.g.vtx a₁ = u ∧ Γ.g.vtx a₂ = u ∧ Γ.g.vtx a₃ = u ∧
      Γ.side (Γ.g.vtx (Γ.g.pair a₁)) = s ∧ Γ.side (Γ.g.vtx (Γ.g.pair a₂)) = s ∧
      Γ.side (Γ.g.vtx (Γ.g.pair a₃)) = !s := by
  obtain ⟨u', hu⟩ := Finset.card_eq_one.mp hD.one_target
  have htgt : ∀ w, Γ.g.kind w = .target ↔ w = u' := fun w => by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u'} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have huu : u = u' := (htgt u).1 hut
  rw [keep_iff] at hk
  push Not at hk
  obtain ⟨s, a₁, ⟨⟨ha₁, hs₁⟩, -⟩, a₂, ⟨⟨ha₂, hs₂⟩, -⟩, hne⟩ := hk
  obtain ⟨a₃, ha₃, hs₃⟩ := hD.target_cut u hut (!s)
  exact ⟨s, a₁, a₂, a₃, hne, ((htgt _).1 ha₁).trans huu.symm,
    ((htgt _).1 ha₂).trans huu.symm, ha₃, hs₁, hs₂, hs₃⟩

/-- **[R.15a.3.E.h2h2] An ear:** two distinct target legs `a ≠ c` into the same vertex `w` of
an order-two `ctCurrent`/`ctQuark` graph are, up to order, a quark leg `a'` and an antiquark leg
`c'` of one flavor `g`, and their far ends are all of the half-edges at `w`. -/
theorem ear_of_two_legs {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) {u w : Fin Γ.g.nV}
    (hut : Γ.g.kind u = .target) {a c : Fin Γ.g.nH} (hac : a ≠ c) (ha : Γ.g.vtx a = u)
    (hc : Γ.g.vtx c = u) (hpa : Γ.g.vtx (Γ.g.pair a) = w) (hpc : Γ.g.vtx (Γ.g.pair c) = w) :
    ∃ a' c' g, Γ.g.vtx a' = u ∧ Γ.g.vtx c' = u ∧ Γ.g.vtx (Γ.g.pair a') = w ∧
      Γ.g.vtx (Γ.g.pair c') = w ∧ Γ.g.field a' = .quark g ∧ Γ.g.field c' = .antiquark g ∧
      (∀ z, Γ.g.vtx z = w → z = Γ.g.pair a' ∨ z = Γ.g.pair c') ∧
      (Γ.g.kind w = .current g ∨ Γ.g.kind w = .ctCurrent g 1 ∨
        Γ.g.kind w = .ctQuark g 1) := by
  have pinv := Γ.g.pair_invol
  have hn : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target :=
    hD.wf.no_target_selfloop a (by rw [ha]; exact hut)
  obtain ⟨y, g, hy, hya, hyf, hcov, hg, hk⟩ := bivalent_partner hD v f hv hpow _ hn
  rw [hpa] at hy hcov hk
  have hcy : Γ.g.pair c = y := by
    rcases hcov _ hpc with h | h
    · exact absurd (Function.Involutive.injective pinv h) hac.symm
    · exact h
  have hfc : Γ.g.field c = (Γ.g.field (Γ.g.pair a)).dual.dual := by
    rw [← hyf, ← hcy, hD.wf.dual c]; cases Γ.g.field c <;> rfl
  have hfa : Γ.g.field a = (Γ.g.field (Γ.g.pair a)).dual := by
    rw [hD.wf.dual a]; cases Γ.g.field a <;> rfl
  have hcov' : ∀ z, Γ.g.vtx z = w → z = Γ.g.pair a ∨ z = Γ.g.pair c := by
    rw [hcy]; exact hcov
  rcases hg with hq | hq
  · rw [hq] at hfa hfc
    exact ⟨c, a, g, hc, ha, hpc, hpa, hfc, hfa, fun z hz => (hcov' z hz).symm, hk⟩
  · rw [hq] at hfa hfc
    exact ⟨a, c, g, ha, hc, hpa, hpc, hfa, hfc, hcov', hk⟩

/-- **[R.15a.3.E.h2h3] The second ear:** in an order-two `ctCurrent`/`ctQuark` graph whose
vertices are the target `u` and two further vertices `w ≠ w'`, if every half-edge at `w` is a
far end of a target leg, a target leg `a` into `w'` has a second target leg `c ≠ a` into `w'`. -/
theorem second_leg {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) {u w w' : Fin Γ.g.nV}
    (hut : Γ.g.kind u = .target) (cover : ∀ x, x = u ∨ x = w ∨ x = w') (huw' : u ≠ w')
    (hw : ∀ z, Γ.g.vtx z = w → Γ.g.vtx (Γ.g.pair z) = u) {a : Fin Γ.g.nH}
    (ha : Γ.g.vtx a = u) (hpa : Γ.g.vtx (Γ.g.pair a) = w') :
    ∃ c, c ≠ a ∧ Γ.g.vtx c = u ∧ Γ.g.vtx (Γ.g.pair c) = w' := by
  have pinv := Γ.g.pair_invol
  have hn : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target :=
    hD.wf.no_target_selfloop a (by rw [ha]; exact hut)
  obtain ⟨y, -, hy, hya, -, hcov, -, -⟩ := bivalent_partner hD v f hv hpow _ hn
  rw [hpa] at hy hcov
  refine ⟨Γ.g.pair y, fun h => hya (by rw [← h, pinv]), ?_, by rw [pinv]; exact hy⟩
  rcases cover (Γ.g.vtx (Γ.g.pair y)) with e | e | e
  · exact e
  · have := hw _ e
    rw [pinv] at this
    exact absurd (hy.symm.trans this) huw'.symm
  · rcases hcov _ e with h | h
    · have hya' : y = a := Function.Involutive.injective pinv h
      rw [hya', ha] at hy
      exact absurd hy huw'
    · exact absurd h (hD.wf.no_external y)

set_option maxHeartbeats 1000000 in
/-- **[R.15a.3.E.h2h4] `ctCurrent` graphs failing `Keep` are two-flavor cat's ears:** an
order-two DIS graph failing [R.15a.3.keep] whose counterterm is a `ctCurrent f 1` is a
labelling of `catEarsCtCurrentLeftFG f g` or `catEarsCtCurrentRightFG f g` ([R.15a.3.E.h2g14a],
[R.15a.3.E.h2g15a]) for the flavor `g` of the other photon vertex. -/
theorem mem_labellings_catEarsCtCurrent_of_not_keep {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : ¬ Keep Γ) (v : Fin Γ.g.nV) (f : Fin nf) (hv : Γ.g.kind v = .ctCurrent f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) :
    ∃ g, Γ ∈ labellings (catEarsCtCurrentLeftFG f g) ∨
      Γ ∈ labellings (catEarsCtCurrentRightFG f g) := by
  classical
  have hv' : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1 := .inl hv
  have pinv := Γ.g.pair_invol
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have htgt : ∀ w, Γ.g.kind w = .target ↔ w = u := fun w => by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  obtain ⟨g1, g2, p, q, hpq, hp, hq, hps, hqs, huniq⟩ := hD.currents
  have cover0 : ∀ w, w = u ∨ w = v ∨ ∃ g, Γ.g.kind w = .current g := by
    intro w
    by_cases hwv : w = v
    · exact .inr (.inl hwv)
    · rcases kind_of_ne_ctVertex hD v hpow w hwv with hk | hk
      · exact .inl ((htgt w).1 hk)
      · exact .inr (.inr hk)
  have hvpq : v = p ∨ v = q := huniq v f (by simp [hv])
  have cover : ∀ w, w = u ∨ w = p ∨ w = q := by
    intro w
    rcases cover0 w with h | h | ⟨g, h⟩
    · exact .inl h
    · rw [h]; exact .inr hvpq
    · exact .inr (huniq w g (by simp [h]))
  have hup : u ≠ p := by rintro rfl; simp [hut] at hp
  have huq : u ≠ q := by rintro rfl; simp [hut] at hq
  have hus : Γ.side u = true := hD.target_side u hut
  -- the far end of a target leg is `p` or `q`, according to its side
  have hpart : ∀ h, Γ.g.vtx h = u → ∀ s, Γ.side (Γ.g.vtx (Γ.g.pair h)) = s →
      Γ.g.vtx (Γ.g.pair h) = (if s then p else q) := by
    intro h hh s hs
    have hn := hD.wf.no_target_selfloop h (by rw [hh]; exact hut)
    rcases cover (Γ.g.vtx (Γ.g.pair h)) with e | e | e
    · exact absurd ((htgt _).2 e) hn
    · rw [e, hps] at hs; subst hs; simpa using e
    · rw [e, hqs] at hs; subst hs; simpa using e
  -- both photon vertices are ears
  have hears : ∃ ap cp gp aq cq gq,
      Γ.g.vtx ap = u ∧ Γ.g.vtx cp = u ∧ Γ.g.vtx (Γ.g.pair ap) = p ∧
      Γ.g.vtx (Γ.g.pair cp) = p ∧ Γ.g.field ap = .quark gp ∧ Γ.g.field cp = .antiquark gp ∧
      (∀ z, Γ.g.vtx z = p → z = Γ.g.pair ap ∨ z = Γ.g.pair cp) ∧
      (Γ.g.kind p = .current gp ∨ Γ.g.kind p = .ctCurrent gp 1 ∨
        Γ.g.kind p = .ctQuark gp 1) ∧
      Γ.g.vtx aq = u ∧ Γ.g.vtx cq = u ∧ Γ.g.vtx (Γ.g.pair aq) = q ∧
      Γ.g.vtx (Γ.g.pair cq) = q ∧ Γ.g.field aq = .quark gq ∧ Γ.g.field cq = .antiquark gq ∧
      (∀ z, Γ.g.vtx z = q → z = Γ.g.pair aq ∨ z = Γ.g.pair cq) ∧
      (Γ.g.kind q = .current gq ∨ Γ.g.kind q = .ctCurrent gq 1 ∨
        Γ.g.kind q = .ctQuark gq 1) := by
    obtain ⟨s, a₁, a₂, a₃, hne, h₁, h₂, h₃, hs₁, hs₂, hs₃⟩ := three_legs_of_not_keep hD hk u hut
    have e₁ := hpart a₁ h₁ s hs₁
    have e₂ := hpart a₂ h₂ s hs₂
    have e₃ := hpart a₃ h₃ _ hs₃
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false] at e₁ e₂ e₃
      obtain ⟨aq, cq, gq, A⟩ := ear_of_two_legs hD v f hv' hpow hut hne h₁ h₂ e₁ e₂
      have hwq : ∀ z, Γ.g.vtx z = q → Γ.g.vtx (Γ.g.pair z) = u := fun z hz => by
        rcases A.2.2.2.2.2.2.1 z hz with h | h <;> rw [h, pinv]
        exacts [A.1, A.2.1]
      obtain ⟨c, hc, hcu, hcp⟩ := second_leg hD v f hv' hpow hut
        (fun x => (cover x).imp_right Or.symm) hup hwq h₃ e₃
      obtain ⟨ap, cp, gp, B⟩ := ear_of_two_legs hD v f hv' hpow hut hc.symm h₃ hcu e₃ hcp
      exact ⟨ap, cp, gp, aq, cq, gq, B.1, B.2.1, B.2.2.1, B.2.2.2.1, B.2.2.2.2.1,
        B.2.2.2.2.2.1, B.2.2.2.2.2.2.1, B.2.2.2.2.2.2.2, A.1, A.2.1, A.2.2.1, A.2.2.2.1,
        A.2.2.2.2.1, A.2.2.2.2.2.1, A.2.2.2.2.2.2.1, A.2.2.2.2.2.2.2⟩
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true] at e₁ e₂ e₃
      obtain ⟨ap, cp, gp, A⟩ := ear_of_two_legs hD v f hv' hpow hut hne h₁ h₂ e₁ e₂
      have hwp : ∀ z, Γ.g.vtx z = p → Γ.g.vtx (Γ.g.pair z) = u := fun z hz => by
        rcases A.2.2.2.2.2.2.1 z hz with h | h <;> rw [h, pinv]
        exacts [A.1, A.2.1]
      obtain ⟨c, hc, hcu, hcq⟩ := second_leg hD v f hv' hpow hut cover huq hwp h₃ e₃
      obtain ⟨aq, cq, gq, B⟩ := ear_of_two_legs hD v f hv' hpow hut hc.symm h₃ hcu e₃ hcq
      exact ⟨ap, cp, gp, aq, cq, gq, A.1, A.2.1, A.2.2.1, A.2.2.2.1, A.2.2.2.2.1,
        A.2.2.2.2.2.1, A.2.2.2.2.2.2.1, A.2.2.2.2.2.2.2, B.1, B.2.1, B.2.2.1, B.2.2.2.1,
        B.2.2.2.2.1, B.2.2.2.2.2.1, B.2.2.2.2.2.2.1, B.2.2.2.2.2.2.2⟩
  obtain ⟨ap, cp, gp, aq, cq, gq, hap, hcp, hpap, hpcp, hfap, hfcp, hcovp, hkp, haq, hcq, hpaq,
    hpcq, hfaq, hfcq, hcovq, hkq⟩ := hears
  let V : Fin 3 → Fin Γ.g.nV := ![u, p, q]
  let H : Fin 8 → Fin Γ.g.nH :=
    ![ap, cp, aq, cq, Γ.g.pair cp, Γ.g.pair ap, Γ.g.pair cq, Γ.g.pair aq]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hup hij | exact huq hij | exact hpq hij | exact hup hij.symm
        | exact huq hij.symm | exact hpq hij.symm
    · rcases cover w with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  have hH : Function.Bijective H := by
    refine ⟨fun i j hij => ?_, fun x => ?_⟩
    · fin_cases i <;> fin_cases j <;> first
        | rfl
        | (exfalso
           have e1 := congrArg Γ.g.vtx hij
           have e2 := congrArg (fun x => Γ.g.vtx (Γ.g.pair x)) hij
           have e3 := congrArg Γ.g.field hij
           simp [H, pinv, hap, hcp, haq, hcq, hpap, hpcp, hpaq, hpcq, hfap, hfcp, hfaq, hfcq,
             hD.wf.dual, FieldKind.dual, hup, huq, hpq, hup.symm, huq.symm, hpq.symm] at e1 e2 e3)
    · rcases cover (Γ.g.vtx x) with h | h | h
      · have hn := hD.wf.no_target_selfloop x (by rw [h]; exact hut)
        rcases cover (Γ.g.vtx (Γ.g.pair x)) with e | e | e
        · exact absurd ((htgt _).2 e) hn
        · rcases hcovp _ e with e' | e' <;> have e'' := Function.Involutive.injective pinv e'
          exacts [⟨0, e''.symm⟩, ⟨1, e''.symm⟩]
        · rcases hcovq _ e with e' | e' <;> have e'' := Function.Involutive.injective pinv e'
          exacts [⟨2, e''.symm⟩, ⟨3, e''.symm⟩]
      · rcases hcovp x h with rfl | rfl
        exacts [⟨5, rfl⟩, ⟨4, rfl⟩]
      · rcases hcovq x h with rfl | rfl
        exacts [⟨7, rfl⟩, ⟨6, rfl⟩]
  have hfield : ∀ h, Γ.g.field (H h) = (catEarsCtCurrentLeftFG gp gq).g.field h ∧
      Γ.g.field (H h) = (catEarsCtCurrentRightFG gq gp).g.field h := by
    intro h; fin_cases h <;> simp [H, hfap, hfcp, hfaq, hfcq, hD.wf.dual, FieldKind.dual]
  rcases hvpq with rfl | rfl
  · -- the counterterm is at the left photon vertex
    have hgp : gp = f := by
      rcases hkp with h | h | h <;> rw [hv] at h <;> simp at h; exact h.symm
    have kq : Γ.g.kind q = .current gq := by
      rcases cover0 q with h | h | ⟨g, h⟩
      · exact absurd h.symm huq
      · exact absurd h.symm hpq
      · rw [h] at hkq ⊢; rcases hkq with h' | h' | h' <;> simp at h'; rw [h']
    subst hgp
    refine ⟨gq, .inl (mem_labellings_of_bijective V H hV hH
      (fun h => by fin_cases h <;> simp [H, V, hap, hcp, haq, hcq, hpap, hpcp, hpaq, hpcq])
      (fun w => by fin_cases w <;> simp [V, hut, hv, kq])
      (fun h => by fin_cases h <;> simp [H, pinv])
      (fun h => (hfield h).1)
      (fun w => by fin_cases w <;> simp [V, hus, hps, hqs]))⟩
  · -- the counterterm is at the right photon vertex
    have hgq : gq = f := by
      rcases hkq with h | h | h <;> rw [hv] at h <;> simp at h; exact h.symm
    have kp : Γ.g.kind p = .current gp := by
      rcases cover0 p with h | h | ⟨g, h⟩
      · exact absurd h.symm hup
      · exact absurd h hpq
      · rw [h] at hkp ⊢; rcases hkp with h' | h' | h' <;> simp at h'; rw [h']
    subst hgq
    refine ⟨gp, .inr (mem_labellings_of_bijective V H hV hH
      (fun h => by fin_cases h <;> simp [H, V, hap, hcp, haq, hcq, hpap, hpcp, hpaq, hpcq])
      (fun w => by fin_cases w <;> simp [V, hut, hv, kp])
      (fun h => by fin_cases h <;> simp [H, pinv])
      (fun h => (hfield h).2)
      (fun w => by fin_cases w <;> simp [V, hus, hps, hqs]))⟩

/-- **[R.15a.3.E.h2h5] The counterterm chain:** in an order-two `ctQuark f 1` graph whose
vertices are the target `u`, two currents `w ≠ w'` and the counterterm `v`, with three distinct
target legs, a half-edge `x` at `v` into `w` forces the chain target–`v`–`w`–target (the other
half `y` at `v` and the other half `m` at `w` are target legs; otherwise at most two target legs
remain) and an ear of flavor `g` at `w'`; these ten half-edges are all of them. -/
theorem quark_chain {Γ : CutGraph nf} (hD : Γ.IsDIS) (v : Fin Γ.g.nV) (f : Fin nf)
    (hv : Γ.g.kind v = .ctQuark f 1) (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0)
    {u w w' : Fin Γ.g.nV} (hut : Γ.g.kind u = .target)
    (cover : ∀ z, z = u ∨ z = w ∨ z = w' ∨ z = v) (huw : u ≠ w) (huw' : u ≠ w') (huv : u ≠ v)
    (hww' : w ≠ w') (hwv : w ≠ v) (hw'v : w' ≠ v)
    (hkw : ∃ g, Γ.g.kind w = .current g) (hkw' : ∃ g, Γ.g.kind w' = .current g)
    {t₁ t₂ t₃ : Fin Γ.g.nH} (ht₁ : Γ.g.vtx t₁ = u) (ht₂ : Γ.g.vtx t₂ = u)
    (ht₃ : Γ.g.vtx t₃ = u) (h12 : t₁ ≠ t₂) (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃)
    {x : Fin Γ.g.nH} (hx : Γ.g.vtx x = v) (hpx : Γ.g.vtx (Γ.g.pair x) = w) :
    ∃ y m a' c' g, Γ.g.vtx y = v ∧ Γ.g.vtx (Γ.g.pair y) = u ∧ Γ.g.vtx m = w ∧
      Γ.g.vtx (Γ.g.pair m) = u ∧
      Γ.g.field y = (Γ.g.field x).dual ∧ Γ.g.field m = (Γ.g.field (Γ.g.pair x)).dual ∧
      (Γ.g.field x = .quark f ∨ Γ.g.field x = .antiquark f) ∧ Γ.g.kind w = .current f ∧
      Γ.g.vtx a' = u ∧ Γ.g.vtx c' = u ∧ Γ.g.vtx (Γ.g.pair a') = w' ∧
      Γ.g.vtx (Γ.g.pair c') = w' ∧ Γ.g.field a' = .quark g ∧ Γ.g.field c' = .antiquark g ∧
      Γ.g.kind w' = .current g ∧
      ∀ z, z = Γ.g.pair y ∨ z = Γ.g.pair m ∨ z = a' ∨ z = c' ∨ z = m ∨ z = Γ.g.pair x ∨
        z = Γ.g.pair c' ∨ z = Γ.g.pair a' ∨ z = x ∨ z = y := by
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hv' : Γ.g.kind v = .ctCurrent f 1 ∨ Γ.g.kind v = .ctQuark f 1 := .inr hv
  have pig : ∀ α β, (∀ t, Γ.g.vtx t = u → t = α ∨ t = β) → False := fun α β h => by
    rcases h t₁ ht₁ with e1 | e1 <;> rcases h t₂ ht₂ with e2 | e2 <;>
      rcases h t₃ ht₃ with e3 | e3 <;>
      first
      | exact h12 (e1.trans e2.symm)
      | exact h13 (e1.trans e3.symm)
      | exact h23 (e2.trans e3.symm)
  have hloc : ∀ t, Γ.g.vtx t = u →
      Γ.g.vtx (Γ.g.pair t) = w ∨ Γ.g.vtx (Γ.g.pair t) = w' ∨ Γ.g.vtx (Γ.g.pair t) = v := by
    intro t ht
    have hn := hD.wf.no_target_selfloop t (by rw [ht]; exact hut)
    rcases cover (Γ.g.vtx (Γ.g.pair t)) with e | e | e | e
    · rw [e] at hn; exact absurd hut hn
    · exact .inl e
    · exact .inr (.inl e)
    · exact .inr (.inr e)
  have hxv : Γ.g.kind (Γ.g.vtx x) ≠ .target := by rw [hx, hv]; simp
  obtain ⟨y, gx, hy, hyx, hfy, hcovv, hgx, hkx⟩ := bivalent_partner hD v f hv' hpow x hxv
  rw [hx] at hy hcovv hkx
  have hgxf : gx = f := by
    rw [hv] at hkx; rcases hkx with h | h | h <;> simp at h; exact h.symm
  rw [hgxf] at hgx
  have hw'k : ∀ z, Γ.g.vtx z = w' → Γ.g.kind (Γ.g.vtx z) ≠ .target := by
    intro z hz; rw [hz]; obtain ⟨g, hg⟩ := hkw'; rw [hg]; simp
  have hpxk : Γ.g.kind (Γ.g.vtx (Γ.g.pair x)) ≠ .target := by
    rw [hpx]; obtain ⟨g, hg⟩ := hkw; rw [hg]; simp
  obtain ⟨m, gw, hm, hmx, hfm, hcovw, hgw, hkw2⟩ := bivalent_partner hD v f hv' hpow _ hpxk
  rw [hpx] at hm hcovw hkw2
  have hlv : ∀ t, Γ.g.vtx t = u → Γ.g.vtx (Γ.g.pair t) = v → t = Γ.g.pair y := by
    intro t ht e
    rcases hcovv _ e with h | h
    · have : t = Γ.g.pair x := by rw [← h, pinv]
      rw [this, hpx] at ht; exact absurd ht.symm huw
    · rw [← h, pinv]
  have hlw : ∀ t, Γ.g.vtx t = u → Γ.g.vtx (Γ.g.pair t) = w → t = Γ.g.pair m := by
    intro t ht e
    rcases hcovw _ e with h | h
    · have : t = x := pinj h
      rw [this, hx] at ht; exact absurd ht.symm huv
    · rw [← h, pinv]
  have hpy : Γ.g.vtx (Γ.g.pair y) = u := by
    rcases cover (Γ.g.vtx (Γ.g.pair y)) with e | e | e | e
    · exact e
    · exfalso
      rcases hcovw _ e with h | h
      · exact hyx (pinj h)
      · have hmy : Γ.g.pair m = y := by rw [← h, pinv]
        obtain ⟨t, ht, hpt⟩ : ∃ t, Γ.g.vtx t = u ∧ Γ.g.vtx (Γ.g.pair t) = w' := by
          rcases hloc t₁ ht₁ with e' | e' | e'
          · have := hlw t₁ ht₁ e'; rw [this, hmy, hy] at ht₁; exact absurd ht₁ huv.symm
          · exact ⟨t₁, ht₁, e'⟩
          · have := hlv t₁ ht₁ e'; rw [this, h, hm] at ht₁; exact absurd ht₁ huw.symm
        obtain ⟨n, -, hn, -, -, hcovw', -, -⟩ := bivalent_partner hD v f hv' hpow _ (hw'k _ hpt)
        rw [hpt] at hn hcovw'
        refine pig t (Γ.g.pair n) fun s hs => ?_
        rcases hloc s hs with e' | e' | e'
        · have := hlw s hs e'; rw [this, hmy, hy] at hs; exact absurd hs huv.symm
        · rcases hcovw' _ e' with h' | h'
          · exact .inl (pinj h')
          · exact .inr (by rw [← h', pinv])
        · have := hlv s hs e'; rw [this, h, hm] at hs; exact absurd hs huw.symm
    · exfalso
      obtain ⟨n, -, hn, -, -, hcovw', -, -⟩ := bivalent_partner hD v f hv' hpow _ (hw'k _ e)
      rw [e] at hn hcovw'
      refine pig (Γ.g.pair m) (Γ.g.pair n) fun s hs => ?_
      rcases hloc s hs with e' | e' | e'
      · exact .inl (hlw s hs e')
      · rcases hcovw' _ e' with h' | h'
        · have := pinj h'; rw [this, hy] at hs; exact absurd hs huv.symm
        · exact .inr (by rw [← h', pinv])
      · have := hlv s hs e'; rw [this, e] at hs; exact absurd hs huw'.symm
    · exfalso
      rcases hcovv _ e with h | h
      · have : Γ.g.pair x = y := by rw [← h, pinv]
        rw [this, hy] at hpx; exact hwv hpx.symm
      · exact hD.wf.no_external y h
  have hpm : Γ.g.vtx (Γ.g.pair m) = u := by
    rcases cover (Γ.g.vtx (Γ.g.pair m)) with e | e | e | e
    · exact e
    · exfalso
      rcases hcovw _ e with h | h
      · have := pinj h; rw [this, hx] at hm; exact hwv hm.symm
      · exact hD.wf.no_external m h
    · exfalso
      obtain ⟨n, -, hn, -, -, hcovw', -, -⟩ := bivalent_partner hD v f hv' hpow _ (hw'k _ e)
      rw [e] at hn hcovw'
      refine pig (Γ.g.pair y) (Γ.g.pair n) fun s hs => ?_
      rcases hloc s hs with e' | e' | e'
      · have := hlw s hs e'; rw [this, e] at hs; exact absurd hs huw'.symm
      · rcases hcovw' _ e' with h' | h'
        · have := pinj h'; rw [this, hm] at hs; exact absurd hs huw.symm
        · exact .inr (by rw [← h', pinv])
      · exact .inl (hlv s hs e')
    · exfalso
      rcases hcovv _ e with h | h
      · exact hmx (by rw [← h, pinv])
      · have : m = Γ.g.pair y := by rw [← h, pinv]
        rw [this, hpy] at hm; exact huw hm
  obtain ⟨t, ht, hpt⟩ : ∃ t, Γ.g.vtx t = u ∧ Γ.g.vtx (Γ.g.pair t) = w' := by
    by_contra hno
    refine pig (Γ.g.pair y) (Γ.g.pair m) fun s hs => ?_
    rcases hloc s hs with e' | e' | e'
    · exact .inr (hlw s hs e')
    · exact absurd ⟨s, hs, e'⟩ hno
    · exact .inl (hlv s hs e')
  obtain ⟨n, -, hn, hnt, -, hcovn, -, -⟩ := bivalent_partner hD v f hv' hpow _ (hw'k _ hpt)
  rw [hpt] at hn hcovn
  have hpn : Γ.g.vtx (Γ.g.pair n) = u := by
    rcases cover (Γ.g.vtx (Γ.g.pair n)) with e | e | e | e
    · exact e
    · exfalso
      rcases hcovw _ e with h | h
      · have := pinj h; rw [this, hx] at hn; exact hw'v hn.symm
      · have : n = Γ.g.pair m := by rw [← h, pinv]
        rw [this, hpm] at hn; exact huw' hn
    · exfalso
      rcases hcovn _ e with h | h
      · have := pinj h; rw [this, ht] at hn; exact huw' hn
      · exact hD.wf.no_external n h
    · exfalso
      rcases hcovv _ e with h | h
      · have : n = Γ.g.pair x := by rw [← h, pinv]
        rw [this, hpx] at hn; exact hww' hn
      · have : n = Γ.g.pair y := by rw [← h, pinv]
        rw [this, hpy] at hn; exact huw' hn
  obtain ⟨a', c', g, ha', hc', hpa', hpc', hfa', hfc', hcov', hk'⟩ :=
    ear_of_two_legs hD v f hv' hpow hut (a := t) (c := Γ.g.pair n)
      (fun h => hnt (by rw [h, pinv])) ht hpn hpt (by rw [pinv]; exact hn)
  have hgwf : gw = f := by
    rw [hD.wf.dual x] at hgw
    rcases hgx with h | h <;> rw [h] at hgw <;> rcases hgw with h' | h' <;>
      simp [FieldKind.dual] at h' <;> exact h'.symm
  obtain ⟨g₁, hg₁⟩ := hkw
  have hkwf : Γ.g.kind w = .current f := by
    rw [hg₁] at hkw2 ⊢; rcases hkw2 with h | h | h <;> simp at h; rw [h, hgwf]
  obtain ⟨g₂, hg₂⟩ := hkw'
  have hkw'g : Γ.g.kind w' = .current g := by
    rw [hg₂] at hk' ⊢; rcases hk' with h | h | h <;> simp at h; rw [h]
  refine ⟨y, m, a', c', g, hy, hpy, hm, hpm, hfy, hfm, hgx, hkwf, ha', hc', hpa', hpc', hfa', hfc',
    hkw'g, fun z => ?_⟩
  rcases cover (Γ.g.vtx z) with e | e | e | e
  · rcases hloc z e with e' | e' | e'
    · rw [hlw z e e']; simp
    · rcases hcov' _ e' with h | h <;> rw [pinj h] <;> simp
    · rw [hlv z e e']; simp
  · rcases hcovw z e with h | h <;> rw [h] <;> simp
  · rcases hcov' z e with h | h <;> rw [h] <;> simp
  · rcases hcovv z e with h | h <;> rw [h] <;> simp

set_option maxHeartbeats 8000000 in
/-- **[R.15a.3.E.h2h6] `ctQuark` graphs failing `Keep` are two-flavor cat's ears:** an
order-two DIS graph failing [R.15a.3.keep] whose counterterm is a `ctQuark f 1` is a labelling
of one of the eight quark-counterterm cat's ears [R.15a.3.E.h2g16a]–[R.15a.3.E.h2g22a],
[R.15a.3.E.h2g11] (counterterm on either leg of either photon vertex, on either side of the
cut) for the flavor `g` of the other photon vertex. -/
theorem mem_labellings_catEarsCtQuark_of_not_keep {Γ : CutGraph nf} (hD : Γ.IsDIS)
    (hk : ¬ Keep Γ) (v : Fin Γ.g.nV) (f : Fin nf) (hv : Γ.g.kind v = .ctQuark f 1)
    (hpow : ∀ w, w ≠ v → (Γ.g.kind w).gPower = 0) :
    ∃ g, Γ ∈ labellings (catEarsCtQuarkLeftFG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkLeft'FG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRightFG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRight'FG f g) ∨
      Γ ∈ labellings (catEarsCtQuarkLeftCut f g) ∨
      Γ ∈ labellings (catEarsCtQuarkLeft'Cut f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRightCut f g) ∨
      Γ ∈ labellings (catEarsCtQuarkRight'Cut f g) := by
  classical
  have pinv := Γ.g.pair_invol
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have htgt : ∀ w, Γ.g.kind w = .target ↔ w = u := fun w => by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut : Γ.g.kind u = .target := (htgt u).2 rfl
  have hus : Γ.side u = true := hD.target_side u hut
  obtain ⟨g1, g2, p, q, hpq, hp, hq, hps, hqs, huniq⟩ := hD.currents
  have cover0 : ∀ w, w = u ∨ w = v ∨ ∃ g, Γ.g.kind w = .current g := by
    intro w
    by_cases hwv : w = v
    · exact .inr (.inl hwv)
    · rcases kind_of_ne_ctVertex hD v hpow w hwv with hk | hk
      · exact .inl ((htgt w).1 hk)
      · exact .inr (.inr hk)
  have cover : ∀ w, w = u ∨ w = p ∨ w = q ∨ w = v := by
    intro w
    rcases cover0 w with h | h | ⟨g, h⟩
    · exact .inl h
    · exact .inr (.inr (.inr h))
    · rcases huniq w g (by simp [h]) with h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
  have hup : u ≠ p := by rintro rfl; simp [hut] at hp
  have huq : u ≠ q := by rintro rfl; simp [hut] at hq
  have hvp : v ≠ p := by rintro rfl; simp [hv] at hp
  have hvq : v ≠ q := by rintro rfl; simp [hv] at hq
  have huv : u ≠ v := by rintro rfl; rw [hut] at hv; cases hv
  have hkp : ∃ g, Γ.g.kind p = .current g := by
    rcases cover0 p with h | h | h
    · exact absurd h.symm hup
    · exact absurd h.symm hvp
    · exact h
  have hkq : ∃ g, Γ.g.kind q = .current g := by
    rcases cover0 q with h | h | h
    · exact absurd h.symm huq
    · exact absurd h.symm hvq
    · exact h
  obtain ⟨s, t₁, t₂, t₃, h12, ht₁, ht₂, ht₃, hs₁, hs₂, hs₃⟩ := three_legs_of_not_keep hD hk u hut
  have h13 : t₁ ≠ t₃ := by rintro rfl; rw [hs₁] at hs₃; cases s <;> simp at hs₃
  have h23 : t₂ ≠ t₃ := by rintro rfl; rw [hs₂] at hs₃; cases s <;> simp at hs₃
  have hstep : ∃ x, Γ.g.vtx x = v ∧ (Γ.g.vtx (Γ.g.pair x) = p ∨ Γ.g.vtx (Γ.g.pair x) = q) := by
    by_contra hno
    have hno' : ∀ x, Γ.g.vtx x = v → Γ.g.vtx (Γ.g.pair x) ≠ p ∧ Γ.g.vtx (Γ.g.pair x) ≠ q :=
      fun x hx => ⟨fun e => hno ⟨x, hx, .inl e⟩, fun e => hno ⟨x, hx, .inr e⟩⟩
    obtain ⟨w, g, hw, hr⟩ := hD.photon_reach v (by rw [hv]; simp)
    have key : ∀ b, Relation.ReflTransGen (fun a b => Γ.g.kind a ≠ .target ∧
        Γ.g.kind b ≠ .target ∧ ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b) v b → b = v := by
      intro b hb
      induction hb with
      | refl => rfl
      | tail _ hab ih =>
        obtain ⟨-, hbt, h, h1, h2⟩ := hab
        rw [ih] at h1
        obtain ⟨n1, n2⟩ := hno' h h1
        rcases cover (Γ.g.vtx (Γ.g.pair h)) with e | e | e | e
        · rw [← h2, e] at hbt; exact absurd hut hbt
        · exact absurd e n1
        · exact absurd e n2
        · rw [← h2]; exact e
    have := key w hr
    rw [this, hv] at hw; simp at hw
  let V : Fin 4 → Fin Γ.g.nV := ![u, p, q, v]
  have hV : Function.Bijective V := by
    refine ⟨fun i j hij => ?_, fun w => ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [V] at hij ⊢ <;>
        first
        | exact hup hij | exact huq hij | exact hpq hij | exact huv hij | exact hvp hij
        | exact hvq hij | exact hup hij.symm | exact huq hij.symm | exact hpq hij.symm
        | exact huv hij.symm | exact hvp hij.symm | exact hvq hij.symm
    · rcases cover w with rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  obtain ⟨x, hx, hpx | hpx⟩ := hstep
  · obtain ⟨y, m, a', c', g, hy, hpy, hm, hpm, hfy, hfm, hfx, hkw, ha', hc', hpa', hpc', hfa',
      hfc', hkw', hall⟩ := quark_chain hD v f hv hpow hut cover hup huq huv hpq hvp.symm
        hvq.symm hkp hkq ht₁ ht₂ ht₃ h12 h13 h23 hx hpx
    refine ⟨g, ?_⟩
    rcases hfx with hF | hF
    · -- quark leg into `v`: `Left` / `LeftCut`
      let H : Fin 10 → Fin Γ.g.nH := ![Γ.g.pair y, Γ.g.pair m, a', c', m, Γ.g.pair x, Γ.g.pair c', Γ.g.pair a', x, y]
      have hH : Function.Bijective H := by
        refine ⟨fun i j hij => ?_, fun z => ?_⟩
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | (exfalso
               have e1 := congrArg Γ.g.vtx hij
               have e2 := congrArg (fun x => Γ.g.vtx (Γ.g.pair x)) hij
               have e3 := congrArg Γ.g.field hij
               simp [H, pinv, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc', hfa',
                 hfc', hD.wf.dual, FieldKind.dual, hup, huq, huv, hpq, hvp, hvq, hup.symm, huq.symm,
                 huv.symm, hpq.symm, hvp.symm, hvq.symm] at e1 e2 e3)
        · rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
            | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
            | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
      have hvtx : ∀ h, Γ.g.vtx (H h) = V ((catEarsCtQuarkLeftFG f g).g.vtx h) := by
        intro h; fin_cases h <;> simp [H, V, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc']
      have hpair : ∀ h, Γ.g.pair (H h) = H ((catEarsCtQuarkLeftFG f g).g.pair h) := by
        intro h; fin_cases h <;> simp [H, pinv]
      have hfield : ∀ h, Γ.g.field (H h) = (catEarsCtQuarkLeftFG f g).g.field h := by
        intro h; fin_cases h <;> simp [H, hF, hfy, hfm, hfa', hfc', hD.wf.dual, FieldKind.dual]
      have hkind : ∀ w, Γ.g.kind (V w) = (catEarsCtQuarkLeftFG f g).g.kind w := by
        intro w; fin_cases w <;> simp [V, hut, hv, hkw, hkw']
      cases hsv : Γ.side v
      · refine .inr (.inr (.inr (.inr (.inl ?_))))
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])
      · refine .inl ?_
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])

    · -- antiquark leg into `v`: `Left'` / `Left'Cut`
      let H : Fin 10 → Fin Γ.g.nH := ![Γ.g.pair m, Γ.g.pair y, a', c', Γ.g.pair x, m, Γ.g.pair c', Γ.g.pair a', y, x]
      have hH : Function.Bijective H := by
        refine ⟨fun i j hij => ?_, fun z => ?_⟩
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | (exfalso
               have e1 := congrArg Γ.g.vtx hij
               have e2 := congrArg (fun x => Γ.g.vtx (Γ.g.pair x)) hij
               have e3 := congrArg Γ.g.field hij
               simp [H, pinv, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc', hfa',
                 hfc', hD.wf.dual, FieldKind.dual, hup, huq, huv, hpq, hvp, hvq, hup.symm, huq.symm,
                 huv.symm, hpq.symm, hvp.symm, hvq.symm] at e1 e2 e3)
        · rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
            | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
            | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
      have hvtx : ∀ h, Γ.g.vtx (H h) = V ((catEarsCtQuarkLeft'FG f g).g.vtx h) := by
        intro h; fin_cases h <;> simp [H, V, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc']
      have hpair : ∀ h, Γ.g.pair (H h) = H ((catEarsCtQuarkLeft'FG f g).g.pair h) := by
        intro h; fin_cases h <;> simp [H, pinv]
      have hfield : ∀ h, Γ.g.field (H h) = (catEarsCtQuarkLeft'FG f g).g.field h := by
        intro h; fin_cases h <;> simp [H, hF, hfy, hfm, hfa', hfc', hD.wf.dual, FieldKind.dual]
      have hkind : ∀ w, Γ.g.kind (V w) = (catEarsCtQuarkLeft'FG f g).g.kind w := by
        intro w; fin_cases w <;> simp [V, hut, hv, hkw, hkw']
      cases hsv : Γ.side v
      · refine .inr (.inr (.inr (.inr (.inr (.inl ?_)))))
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])
      · refine .inr (.inl ?_)
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])

  · obtain ⟨y, m, a', c', g, hy, hpy, hm, hpm, hfy, hfm, hfx, hkw, ha', hc', hpa', hpc', hfa',
      hfc', hkw', hall⟩ := quark_chain hD v f hv hpow hut
        (fun z => by
          rcases cover z with h | h | h | h
          exacts [.inl h, .inr (.inr (.inl h)), .inr (.inl h), .inr (.inr (.inr h))])
        huq hup huv hpq.symm hvq.symm hvp.symm hkq hkp ht₁ ht₂ ht₃ h12 h13 h23 hx hpx
    refine ⟨g, ?_⟩
    rcases hfx with hF | hF
    · -- quark leg into `v`: `Right` / `RightCut`
      let H : Fin 10 → Fin Γ.g.nH := ![a', c', Γ.g.pair y, Γ.g.pair m, Γ.g.pair c', Γ.g.pair a', m, Γ.g.pair x, x, y]
      have hH : Function.Bijective H := by
        refine ⟨fun i j hij => ?_, fun z => ?_⟩
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | (exfalso
               have e1 := congrArg Γ.g.vtx hij
               have e2 := congrArg (fun x => Γ.g.vtx (Γ.g.pair x)) hij
               have e3 := congrArg Γ.g.field hij
               simp [H, pinv, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc', hfa',
                 hfc', hD.wf.dual, FieldKind.dual, hup, huq, huv, hpq, hvp, hvq, hup.symm, huq.symm,
                 huv.symm, hpq.symm, hvp.symm, hvq.symm] at e1 e2 e3)
        · rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
            | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
            | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
      have hvtx : ∀ h, Γ.g.vtx (H h) = V ((catEarsCtQuarkRightFG f g).g.vtx h) := by
        intro h; fin_cases h <;> simp [H, V, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc']
      have hpair : ∀ h, Γ.g.pair (H h) = H ((catEarsCtQuarkRightFG f g).g.pair h) := by
        intro h; fin_cases h <;> simp [H, pinv]
      have hfield : ∀ h, Γ.g.field (H h) = (catEarsCtQuarkRightFG f g).g.field h := by
        intro h; fin_cases h <;> simp [H, hF, hfy, hfm, hfa', hfc', hD.wf.dual, FieldKind.dual]
      have hkind : ∀ w, Γ.g.kind (V w) = (catEarsCtQuarkRightFG f g).g.kind w := by
        intro w; fin_cases w <;> simp [V, hut, hv, hkw, hkw']
      cases hsv : Γ.side v
      · refine .inr (.inr (.inl ?_))
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inl ?_))))))
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])

    · -- antiquark leg into `v`: `Right'` / `Right'Cut`
      let H : Fin 10 → Fin Γ.g.nH := ![a', c', Γ.g.pair m, Γ.g.pair y, Γ.g.pair c', Γ.g.pair a', Γ.g.pair x, m, y, x]
      have hH : Function.Bijective H := by
        refine ⟨fun i j hij => ?_, fun z => ?_⟩
        · fin_cases i <;> fin_cases j <;> first
            | rfl
            | (exfalso
               have e1 := congrArg Γ.g.vtx hij
               have e2 := congrArg (fun x => Γ.g.vtx (Γ.g.pair x)) hij
               have e3 := congrArg Γ.g.field hij
               simp [H, pinv, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc', hfa',
                 hfc', hD.wf.dual, FieldKind.dual, hup, huq, huv, hpq, hvp, hvq, hup.symm, huq.symm,
                 huv.symm, hpq.symm, hvp.symm, hvq.symm] at e1 e2 e3)
        · rcases hall z with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            first
            | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩
            | exact ⟨4, rfl⟩ | exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩
            | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
      have hvtx : ∀ h, Γ.g.vtx (H h) = V ((catEarsCtQuarkRight'FG f g).g.vtx h) := by
        intro h; fin_cases h <;> simp [H, V, hx, hy, hpx, hpy, hm, hpm, ha', hc', hpa', hpc']
      have hpair : ∀ h, Γ.g.pair (H h) = H ((catEarsCtQuarkRight'FG f g).g.pair h) := by
        intro h; fin_cases h <;> simp [H, pinv]
      have hfield : ∀ h, Γ.g.field (H h) = (catEarsCtQuarkRight'FG f g).g.field h := by
        intro h; fin_cases h <;> simp [H, hF, hfy, hfm, hfa', hfc', hD.wf.dual, FieldKind.dual]
      have hkind : ∀ w, Γ.g.kind (V w) = (catEarsCtQuarkRight'FG f g).g.kind w := by
        intro w; fin_cases w <;> simp [V, hut, hv, hkw, hkw']
      cases hsv : Γ.side v
      · refine .inr (.inr (.inr (.inl ?_)))
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])
      · refine .inr (.inr (.inr (.inr (.inr (.inr (.inr ?_))))))
        exact mem_labellings_of_bijective V H hV hH hvtx hkind hpair hfield
          (fun w => by fin_cases w <;> simp [V, hus, hps, hqs, hsv])

end DISFact.CtGraphs
