import DISFact.Assembly.UVCancelCatEars
import DISFact.Assembly.CtClassifyLegs

/-!
# [R.15a.3.E.h2h] Classification of the order-two counterterm graphs failing `Keep`

Without [R.15a.3.keep] the target of an order-two `ctCurrent`/`ctQuark` graph has at least three
legs, two of them on one side ([R.15a.3.E.h2h1]). Every non-target vertex is bivalent
([R.15a.3.p2h.h13]), so two legs into the same vertex close an "ear" ([R.15a.3.E.h2h2]), and
the other photon vertex then also carries two target legs ([R.15a.3.E.h2h3]). For a `ctCurrent`
counterterm this identifies the graph as a two-flavor cat's ears ([R.15a.3.E.h2h4]). Plan in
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

end DISFact.CtGraphs
