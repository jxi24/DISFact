import DISFact.Graphs.PartonicValues
import DISFact.Graphs.PartonicRealZ
import DISFact.Graphs.PartonicLabellings
import DISFact.Graphs.PartonicPhaseSpace
import DISFact.Regions.TargetTop

/-! # Graph-to-kernel obligations for the partonic agreement checks -/

namespace DISFact.PartonicEval

open Set Complex MeasureTheory _root_.DISFact.GE

/-- **[G.37.R14.check.k1]** The order-two DIS graphs with two cut lines. -/
noncomputable abbrev twoBodyDISGraphs (nf : ℕ) :=
  (disGraphs nf 2).filter (fun Γ => (cutReps (Γ := Γ)).length = 2)

/-- **[G.37.R14.check.k3]** A nonzero two-cut coefficient comes from a nonzero
pinned two-body profile at some interior momentum fraction. -/
private theorem exists_disTwoBody_of_nonzero (th : QCDTheory) (ct : CounterTerms th.nf)
    (a : Parton th.nf) (Γ : CutGraph th.nf) (Q μ : ℝ) (ε : ℂ)
    (hΓ : Γ ∈ twoBodyDISGraphs th.nf)
    (hn : partonicDISValue th radialDimReg ct a Γ .F2 Q μ ε ≠ 0) :
    ∃ (hQ : 0 < Q) (z : ℝ) (hz : 0 < z) (R : MomentumRouting Γ)
        (hL hR h : Fin Γ.g.nH) (L : FullLoop Γ) (c : Fin Γ.g.loops → ℤ),
      z < 1 ∧ Γ.IsDIS ∧ partonicTreeLegs Γ a ∧
        disTwoBody (disTerm th ct R .F2 Q μ z hQ hz) a hL hR h L c z ε ≠ 0 := by
  classical
  obtain ⟨hm, hlen⟩ := Finset.mem_filter.mp hΓ
  obtain ⟨h, k, hcut⟩ := List.length_eq_two.mp hlen
  have hg : Γ.g.gPower = 2 := by
    simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
    exact hm.2
  by_contra hex
  apply hn
  simp only [partonicDISValue, hg, show (2 : ℕ) ≠ 0 by decide, ite_false, ite_true]
  unfold disOneLoop
  split
  · rename_i hQ
    split
    · rename_i hadm
      split
      · rfl
      · rename_i R _
        dsimp only
        split_ifs
        · rfl
        · simp only [hcut]
          split
          · rename_i j c _
            let profile (a : Parton th.nf) (z : ℝ) : ℂ :=
              if hz : 0 < z ∧ z < 1 then
                let t := disTerm th ct R .F2 Q μ z hQ hz.1
                match externalPoint R t.kin.q with
                | some (hL, hR, L) => disTwoBody t a hL hR h L c z ε
                | none => 0
              else 0
            have hp : profile a = 0 := by
              funext z
              change _ = 0
              unfold profile
              split_ifs with hz
              · dsimp only
                split
                · rename_i hL hR L _
                  by_contra hval
                  exact hex ⟨hQ, z, hz.1, R, hL, hR, h, L, c, hz.2, hadm.1, hadm.2, hval⟩
                · rfl
              · rfl
            have hdelta : DR.endpointRegAny (0 : ℝ → ℂ) 1 = 0 := by
              unfold DR.endpointRegAny
              split
              · rw [DR.endpointReg_eq_integral _ (by norm_num) IntervalIntegrable.zero]
                exact intervalIntegral.integral_zero
              · rfl
            cases a with
            | quark f =>
              change (⟨DR.endpointRegAny (profile (.quark f)) 1, profile (.quark f), 0⟩ :
                CoeffFn) = 0
              rw [hp, hdelta]
              rfl
            | antiquark f =>
              change (⟨DR.endpointRegAny (profile (.antiquark f)) 1, profile (.antiquark f), 0⟩ :
                CoeffFn) = 0
              rw [hp, hdelta]
              rfl
            | gluon =>
              change (⟨0, 0, profile .gluon⟩ : CoeffFn) = 0
              rw [hp]
              rfl
          · rfl
    · rfl
  · rfl

/-- **[G.37.R14.check.k2]** A labelled real-emission product. -/
abbrev realEmissionLabelling {nf : ℕ} (f : Fin nf)
    (i : Bool × Bool) (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) :=
  (realEmissionRep f i.1 i.2).relabel σ.1 σ.2

/-- **[G.37.G9.check.k2]** A labelled fusion product, indexed also by its produced flavour. -/
abbrev gluonFusionLabelling {nf : ℕ} (i : Fin nf × (Bool × Bool))
    (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) :=
  (gluonFusionRep i.1 i.2.1 i.2.2).relabel σ.1 σ.2

set_option maxHeartbeats 2500000 in
/-- **[G.37.R14.check.k3.inj]** The target's quark leg anchors the order of the
fermion chain and fixes the labels of the real-emission product. -/
private theorem realEmissionLabelling_injective {nf : ℕ} (f : Fin nf) :
    Function.Injective (fun x : (Bool × Bool) × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
      realEmissionLabelling f x.1 x.2) := by
  rintro ⟨⟨l, r⟩, sV, sH⟩ ⟨⟨l', r'⟩, tV, tH⟩ eq
  let A := realEmissionRep f l r
  let B := realEmissionRep f l' r'
  change A.relabel sV sH = B.relabel tV tH at eq
  have eg := congrArg CutGraph.g eq
  injection eg with _ _ hv hk hp hf
  let v := sV.trans tV.symm
  let h := sH.trans tH.symm
  have kind (j : Fin 5) : A.g.kind j = B.g.kind (v j) := by
    simpa [v] using congrFun hk (sV j)
  have field (j : Fin 12) : A.g.field j = B.g.field (h j) := by
    simpa [h] using congrFun hf (sH j)
  have vtx (j : Fin 12) : v (A.g.vtx j) = B.g.vtx (h j) := by
    simpa [v, h] using congrArg tV.symm (congrFun hv (sH j))
  have pair (j : Fin 12) : h (A.g.pair j) = B.g.pair (h j) := by
    simpa [h] using congrArg tH.symm (congrFun hp (sH j))
  have sideRaw : (fun j => A.side (sV.symm j)) = (fun j => B.side (tV.symm j)) := by
    injection eq
  have side (j : Fin 5) : A.side j = B.side (v j) := by
    simpa [v] using congrFun sideRaw (sV j)
  have v0 : v 0 = 0 := by
    have hh : B.g.kind (v 0) = .target := (kind 0).symm
    generalize v 0 = j at hh ⊢
    fin_cases j <;> simp [B] at hh ⊢ <;> split at hh <;> cases hh
  have qAt (j : Fin 12) (w : Fin 5) (hj : B.g.field j = .quark f) (hw : B.g.vtx j = w) :
      j = (![0, 2, 4, 6, 9] : Fin 5 → Fin 12) w := by
    fin_cases j <;> simp [B] at hj hw ⊢ <;> subst w <;> rfl
  have mateFixed (j k : Fin 12) (ha : A.g.pair j = k) (hb : B.g.pair j = k)
      (hj : h j = j) : h k = k := by rw [← ha, pair, hj, hb]
  have vertexFixed (j : Fin 12) (w : Fin 5) (ha : A.g.vtx j = w) (hb : B.g.vtx j = w)
      (hj : h j = j) : v w = w := calc
    v w = v (A.g.vtx j) := congrArg v ha.symm
    _ = B.g.vtx (h j) := vtx j
    _ = w := by rw [hj, hb]
  have h0 : h 0 = 0 := qAt _ 0 (field 0).symm ((vtx 0).symm.trans v0)
  have h7 : h 7 = 7 := mateFixed 0 7 rfl rfl h0
  have v3 : v 3 = 3 := vertexFixed 7 3 rfl rfl h7
  have h6 : h 6 = 6 :=
    qAt _ 3 (field 6).symm ((vtx 6).symm.trans v3)
  have h3 : h 3 = 3 := mateFixed 6 3 rfl rfl h6
  have v1 : v 1 = 1 := vertexFixed 3 1 rfl rfl h3
  have h2 : h 2 = 2 :=
    qAt _ 1 (field 2).symm ((vtx 2).symm.trans v1)
  have h5 : h 5 = 5 := mateFixed 2 5 rfl rfl h2
  have v2 : v 2 = 2 := vertexFixed 5 2 rfl rfl h5
  have h4 : h 4 = 4 :=
    qAt _ 2 (field 4).symm ((vtx 4).symm.trans v2)
  have h10 : h 10 = 10 := mateFixed 4 10 rfl rfl h4
  have v4 : v 4 = 4 := vertexFixed 10 4 rfl rfl h10
  have h9 : h 9 = 9 :=
    qAt _ 4 (field 9).symm ((vtx 9).symm.trans v4)
  have h1 : h 1 = 1 := mateFixed 9 1 rfl rfl h9
  have sideEdge : B.side (B.g.vtx (h 8)) = true := by
    rw [← vtx, ← side]
    cases l <;> rfl
  have h8 : h 8 = 8 := by
    have hg : B.g.field (h 8) = .gluon := (field 8).symm
    generalize h 8 = j at hg sideEdge ⊢
    fin_cases j <;> first
    | rfl
    | solve | cases hg
    | cases r' <;> cases sideEdge
  have h11 : h 11 = 11 := mateFixed 8 11 rfl rfl h8
  have hl : l = l' := by
    have e := kind 1
    rw [v1] at e
    cases l <;> cases l' <;> first | rfl | cases e
  have hr : r = r' := by
    have e := kind 2
    rw [v2] at e
    cases r <;> cases r' <;> first | rfl | cases e
  have ev : sV = tV := by
    apply Equiv.ext
    intro j
    apply tV.symm.injective
    change v j = tV.symm (tV j)
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> assumption
  have eh : sH = tH := by
    apply Equiv.ext
    intro j
    apply tH.symm.injective
    change h j = tH.symm (tH j)
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> assumption
  exact by rw [hl, hr, ev, eh]

/-- **[G.37.R14.check.k3]** (TODO) Classify the support of the quark two-particle
evaluator. A surviving open chain visits the two currents and the two quark–gluon
vertices, with one gluon vertex on each side and the cut crossing the chain once. -/
theorem realEmission_labellings (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) :
    let C := fun Γ => partonicDISValue th radialDimReg ct (.quark f) Γ .F2 Q μ ε
    Function.Injective (fun x : (Bool × Bool) × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
      realEmissionLabelling f x.1 x.2) ∧
    (∀ Γ ∈ twoBodyDISGraphs th.nf, C Γ ≠ 0 → ∃ i σ, realEmissionLabelling f i σ = Γ) := by
  refine ⟨realEmissionLabelling_injective f, ?_⟩
  intro Γ hΓ hn
  obtain ⟨hQ, z, hz, R, hL, hR, h, L, c, hz₁, hadm, hlegs, hvalue⟩ :=
    exists_disTwoBody_of_nonzero th ct (.quark f) Γ Q μ ε hΓ hn
  cases hchain : openChain (disTerm th ct R .F2 Q μ z hQ hz) with
  | none => exact (hvalue (disTwoBody_quark_of_openChain_none _ _ _ _ _ _ _ _ _ hchain)).elim
  | some chain =>
    clear hn hvalue
    have hkind (v) (hv : Γ.g.kind v ≠ .target) :
        (∃ f, Γ.g.kind v = .qqg f ∨ Γ.g.kind v = .current f) ∨
          ∃ f j, Γ.g.kind v = .ctQuark f j ∨ Γ.g.kind v = .ctCurrent f j := by
      unfold openChain at hchain
      split at hchain
      · contradiction
      · split at hchain
        · contradiction
        · dsimp only at hchain
          split_ifs at hchain with hvalid
          · have hall := (Bool.and_eq_true_iff.mp hvalid).2
            have hvertex := List.all_eq_true.mp hall v (List.mem_finRange v)
            cases hk : Γ.g.kind v <;> simp_all
    -- Recover both label permutations from the surviving open chain.
    sorry

set_option maxHeartbeats 2500000 in
/-- **[G.37.G9.check.k3.inj]** The left quark cut anchors the fermion cycle.
Its orientation fixes both permutations and identifies the produced flavour. -/
private theorem gluonFusionLabelling_injective {nf : ℕ} :
    Function.Injective (fun x : (Fin nf × (Bool × Bool)) × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
      gluonFusionLabelling x.1 x.2) := by
  rintro ⟨⟨f, l, r⟩, sV, sH⟩ ⟨⟨f', l', r'⟩, tV, tH⟩ eq
  let A := gluonFusionRep f l r
  let B := gluonFusionRep f' l' r'
  change A.relabel sV sH = B.relabel tV tH at eq
  have eg := congrArg CutGraph.g eq
  injection eg with _ _ hv hk hp hf
  let v := sV.trans tV.symm
  let h := sH.trans tH.symm
  have kind (j : Fin 5) : A.g.kind j = B.g.kind (v j) := by
    simpa [v] using congrFun hk (sV j)
  have field (j : Fin 12) : A.g.field j = B.g.field (h j) := by
    simpa [h] using congrFun hf (sH j)
  have vtx (j : Fin 12) : v (A.g.vtx j) = B.g.vtx (h j) := by
    simpa [v, h] using congrArg tV.symm (congrFun hv (sH j))
  have pair (j : Fin 12) : h (A.g.pair j) = B.g.pair (h j) := by
    simpa [h] using congrArg tH.symm (congrFun hp (sH j))
  have sideRaw : (fun j => A.side (sV.symm j)) = (fun j => B.side (tV.symm j)) := by
    injection eq
  have side (j : Fin 5) : A.side j = B.side (v j) := by
    simpa [v] using congrFun sideRaw (sV j)
  have v0 : v 0 = 0 := by
    have hh : B.g.kind (v 0) = .target := (kind 0).symm
    generalize v 0 = j at hh ⊢
    fin_cases j <;> simp [B] at hh ⊢ <;> split at hh <;> cases hh
  have qAt (j : Fin 12) (w : Fin 5) (hj : B.g.field j = .quark f) (hw : B.g.vtx j = w) :
      j = (![0, 2, 4, 6, 8] : Fin 5 → Fin 12) w := by
    fin_cases j <;> simp [B] at hj hw ⊢ <;> subst w <;> rfl
  have mateFixed (j k : Fin 12) (ha : A.g.pair j = k) (hb : B.g.pair j = k)
      (hj : h j = j) : h k = k := by rw [← ha, pair, hj, hb]
  have vertexFixed (j : Fin 12) (w : Fin 5) (ha : A.g.vtx j = w) (hb : B.g.vtx j = w)
      (hj : h j = j) : v w = w := calc
    v w = v (A.g.vtx j) := congrArg v ha.symm
    _ = B.g.vtx (h j) := vtx j
    _ = w := by rw [hj, hb]
  have leftEdge (j : Fin 12) : B.side (B.g.vtx (h j)) = A.side (A.g.vtx j) := by
    rw [← vtx, ← side]
  have rightEdge (j : Fin 12) :
      B.side (B.g.vtx (B.g.pair (h j))) = A.side (A.g.vtx (A.g.pair j)) := by
    rw [← pair, leftEdge]
  have h4 : h 4 = 4 := by
    have hf4 : B.g.field (h 4) = .quark f := (field 4).symm
    have hleft : B.side (B.g.vtx (h 4)) = true := leftEdge 4
    have hright : B.side (B.g.vtx (B.g.pair (h 4))) = false := rightEdge 4
    generalize h 4 = j at hf4 hleft hright ⊢
    fin_cases j <;> simp [B] at hf4 hleft hright ⊢
  have hf' : f = f' := by
    have ef := field 4
    rw [h4] at ef
    exact FieldKind.quark.inj ef
  have h5 : h 5 = 5 := mateFixed 4 5 rfl rfl h4
  have v3 : v 3 = 3 := vertexFixed 5 3 rfl rfl h5
  have h6 : h 6 = 6 := qAt _ 3 (field 6).symm ((vtx 6).symm.trans v3)
  have h7 : h 7 = 7 := mateFixed 6 7 rfl rfl h6
  have v4 : v 4 = 4 := vertexFixed 7 4 rfl rfl h7
  have h8 : h 8 = 8 := qAt _ 4 (field 8).symm ((vtx 8).symm.trans v4)
  have h9 : h 9 = 9 := mateFixed 8 9 rfl rfl h8
  have v1 : v 1 = 1 := vertexFixed 9 1 rfl rfl h9
  have h2 : h 2 = 2 := qAt _ 1 (field 2).symm ((vtx 2).symm.trans v1)
  have h3 : h 3 = 3 := mateFixed 2 3 rfl rfl h2
  have v2 : v 2 = 2 := vertexFixed 3 2 rfl rfl h3
  have h0 : h 0 = 0 := by
    have ht : B.g.vtx (h 0) = 0 := (vtx 0).symm.trans v0
    have hleft : B.side (B.g.vtx (B.g.pair (h 0))) = true := by
      rw [rightEdge]
      cases l <;> rfl
    generalize h 0 = j at ht hleft ⊢
    fin_cases j <;> cases l' <;> cases r' <;> simp [B] at ht hleft ⊢
  have h10 : h 10 = 10 := mateFixed 0 10 rfl rfl h0
  have h1 : h 1 = 1 := by
    have ht : B.g.vtx (h 1) = 0 := (vtx 1).symm.trans v0
    have hne : h 1 ≠ 0 := by
      rw [← h0]
      exact fun e => (by decide : (1 : Fin 12) ≠ 0) (h.injective e)
    generalize h 1 = j at ht hne ⊢
    fin_cases j <;> cases l' <;> cases r' <;> simp [B] at ht hne ⊢
  have h11 : h 11 = 11 := mateFixed 1 11 rfl rfl h1
  have hl : l = l' := by
    have e := kind 1
    rw [v1] at e
    cases l <;> cases l' <;> first | rfl | cases e
  have hr : r = r' := by
    have e := kind 3
    rw [v3] at e
    cases r <;> cases r' <;> first | rfl | cases e
  have ev : sV = tV := by
    apply Equiv.ext
    intro j
    apply tV.symm.injective
    change v j = tV.symm (tV j)
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> assumption
  have eh : sH = tH := by
    apply Equiv.ext
    intro j
    apply tH.symm.injective
    change h j = tH.symm (tH j)
    rw [Equiv.symm_apply_apply]
    fin_cases j <;> assumption
  exact by rw [hf', hl, hr, ev, eh]

/-- **[G.37.G9.check.k3]** (TODO) Classify the support of the gluon two-particle
evaluator. A surviving fermion cycle has one current and one target-gluon
attachment on each side, with two crossings and a common flavour. -/
theorem gluonFusion_labellings (th : QCDTheory) (ct : CounterTerms th.nf)
    (Q μ : ℝ) (ε : ℂ) :
    let C := fun Γ => partonicDISValue th radialDimReg ct .gluon Γ .F2 Q μ ε
    Function.Injective
      (fun x : (Fin th.nf × (Bool × Bool)) × (Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12)) =>
        gluonFusionLabelling x.1 x.2) ∧
    (∀ Γ ∈ twoBodyDISGraphs th.nf, C Γ ≠ 0 → ∃ i σ, gluonFusionLabelling i σ = Γ) := by
  refine ⟨gluonFusionLabelling_injective, ?_⟩
  intro Γ hΓ hn
  obtain ⟨hQ, z, hz, R, hL, hR, h, L, c, hz₁, hadm, hlegs, hvalue⟩ :=
    exists_disTwoBody_of_nonzero th ct .gluon Γ Q μ ε hΓ hn
  cases hcycle : fusionCycle Γ with
  | none => exact (hvalue (disTwoBody_gluon_of_fusionCycle_none _ _ _ _ _ _ _ _ hcycle)).elim
  | some cycle =>
    clear hn hvalue
    have hkind (v) (hv : Γ.g.kind v ≠ .target) :
        (∃ f, Γ.g.kind v = .qqg f) ∨ ∃ f, Γ.g.kind v = .current f := by
      unfold fusionCycle at hcycle
      simp only [bind, Option.bind] at hcycle
      split at hcycle
      · contradiction
      · dsimp only at hcycle
        split at hcycle
        · rename_i hvalid
          obtain ⟨_, hall⟩ := Bool.and_eq_true_iff.mp hvalid
          have hvertex := List.all_eq_true.mp hall v (List.mem_finRange v)
          cases hk : Γ.g.kind v <;> simp_all
        · contradiction
    obtain ⟨vT, hvT⟩ := Finset.card_eq_one.mp hadm.one_target
    have htarget : Γ.g.kind vT = .target := by
      have hmem : vT ∈ Γ.verticesOfKind .target := by rw [hvT]; simp
      simpa [CutGraph.verticesOfKind] using hmem
    unfold partonicTreeLegs at hlegs
    have hfield (e) (he : Γ.g.vtx e = vT) : Γ.g.field e = .gluon := by
      let legs := (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
      have hmem : e ∈ legs := by simp [legs, he, htarget]
      have hm : (Γ.g.field e, Γ.side (Γ.g.vtx (Γ.g.pair e))) ∈
          (↑(legs.map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) :
            Multiset (FieldKind th.nf × Bool)) := List.mem_map.mpr ⟨e, hmem, rfl⟩
      change (↑(legs.map fun h => (Γ.g.field h, Γ.side (Γ.g.vtx (Γ.g.pair h)))) :
          Multiset (FieldKind th.nf × Bool)) = _ at hlegs
      rw [hlegs] at hm
      exact (Multiset.mem_cons.mp hm).elim (congrArg Prod.fst)
        (fun hr => congrArg Prod.fst (Multiset.mem_singleton.mp hr))
    obtain ⟨eL, heL, hsL⟩ := hadm.target_cut vT htarget true
    obtain ⟨eR, heR, hsR⟩ := hadm.target_cut vT htarget false
    have hattach (e) (he : Γ.g.vtx e = vT) :
        ∃ f, Γ.g.kind (Γ.g.vtx (Γ.g.pair e)) = .qqg f := by
      have ht := hadm.inner_of_gluon_leg (he ▸ htarget) (hfield e he)
      rcases hkind _ ht.1.1 with hq | ⟨f, hf⟩
      · exact hq
      · simp [CutGraph.Inner, hf] at ht
    obtain ⟨fL, hfL⟩ := hattach eL heL
    obtain ⟨fR, hfR⟩ := hattach eR heR
    let x := Γ.g.vtx (Γ.g.pair eL)
    let y := Γ.g.vtx (Γ.g.pair eR)
    have hxy : x ≠ y := fun eq => by
      change Γ.side x = true at hsL
      change Γ.side y = false at hsR
      rw [eq, hsR] at hsL
      contradiction
    have hg : Γ.g.gPower ≤ 2 := by
      have hm := (Finset.mem_filter.mp hΓ).1
      simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hm
      exact hm.2.le
    have hx : Γ.Inner x := by change Γ.g.kind x = .qqg fL at hfL; simp [CutGraph.Inner, hfL]
    have hy : Γ.Inner y := by change Γ.g.kind y = .qqg fR at hfR; simp [CutGraph.Inner, hfR]
    have hqqg (u) (fu : Fin th.nf) (hu : Γ.g.kind u = .qqg fu) : u = x ∨ u = y := by
      by_contra! h
      have hi : Γ.Inner u := by simp [CutGraph.Inner, hu]
      exact hadm.not_three_inner hg hi hx hy h.1 h.2 hxy
    -- Recover the flavour and both label permutations from the surviving cycle.
    sorry

/-- **[G.37.R14.check.k4]** (TODO) Transport the real-emission routed chain. If the
first cut changes, apply [G.37.R14.check.ps2] after matching the on-shell momenta. -/
theorem realEmission_relabel_value (th : QCDTheory) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (i : Bool × Bool) (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12))
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    partonicDISValue th radialDimReg ct (.quark f) (realEmissionLabelling f i σ) .F2 Q μ ε =
      partonicDISValue th radialDimReg ct (.quark f) (realEmissionRep f i.1 i.2) .F2 Q μ ε := by
  sorry

/-- **[G.37.G9.check.k4]** (TODO) Transport the fusion trace and both positive-energy
slashes, using cyclicity of the trace and the two-body reflection if needed. -/
theorem gluonFusion_relabel_value (th : QCDTheory) (ct : CounterTerms th.nf)
    (i : Fin th.nf × (Bool × Bool)) (σ : Equiv.Perm (Fin 5) × Equiv.Perm (Fin 12))
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    partonicDISValue th radialDimReg ct .gluon (gluonFusionLabelling i σ) .F2 Q μ ε =
      partonicDISValue th radialDimReg ct .gluon (gluonFusionRep i.1 i.2.1 i.2.2) .F2 Q μ ε := by
  sorry

/-- **[G.37.R14.check.k5]** (TODO) The real-emission products have integrable
profiles and compatible endpoint continuations in the convergence strip. -/
theorem realEmission_rep_integrable (th : QCDTheory) (ct : CounterTerms th.nf)
    (f : Fin th.nf) (i : Bool × Bool) (Q μ : ℝ) (ε : ℂ)
    (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    let C := partonicDISValue th radialDimReg ct (.quark f) (realEmissionRep f i.1 i.2) .F2 Q μ ε
    IntervalIntegrable C.plus volume 0 1 ∧
      C.delta = (∫ z in (0 : ℝ)..1, C.plus z) ∧ C.reg = 0 := by
  sorry

/-- **[G.37.G9.check.k5]** (TODO) The fusion products' profiles are integrable in
the convergence strip, using the transverse gluon density before taking their sum. -/
theorem gluonFusion_rep_integrable (th : QCDTheory) (ct : CounterTerms th.nf)
    (i : Fin th.nf × (Bool × Bool)) (Q μ : ℝ) (ε : ℂ)
    (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) :
    IntervalIntegrable
      (partonicDISValue th radialDimReg ct .gluon (gluonFusionRep i.1 i.2.1 i.2.2) .F2 Q μ ε).reg
      volume 0 1 := by
  sorry

/-- **[G.37.R14.check.k6]** (TODO) Reduce the four routed Dirac words and their
colour contractions to the quark kernels [G.37.R6a,b]. -/
theorem realEmission_rep_kernel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
      (∑ i : Bool × Bool, (partonicDISValue th radialDimReg ct (.quark f)
        (realEmissionRep f i.1 i.2) .F2 Q μ ε).plus z) =
      (th.charge f : ℂ) ^ 2 * ((z : ℂ) * PartonicR.realC2 μ (Q ^ 2) ε z) := by
  sorry

/-- **[G.37.G9.check.k6]** (TODO) Reduce the four fusion trace products at fixed
flavour to the fusion kernels [G.37.G5a,b]. After summing the four products the
longitudinal pieces of the external polarization sum cancel. -/
theorem gluonFusion_rep_kernel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ) (hGauge : th.gaugeParam = 1)
    (hε : ε.re < 0) (hNorm : ‖ε‖ < 1) {z : ℝ} (hz : z ∈ Ioo (0 : ℝ) 1) :
    (Nat.factorial 5 * Nat.factorial 12 : ℂ) *
      (∑ i : Bool × Bool, (partonicDISValue th radialDimReg ct .gluon
        (gluonFusionRep f i.1 i.2) .F2 Q μ ε).reg z) =
      (th.charge f : ℂ) ^ 2 * ((z : ℂ) * PartonicR.gluonC2 μ (Q ^ 2) ε z) := by
  sorry

/-- **[G.37.V6.check.k1]** The chosen triangle graph, with the quark-target legs
kept in quark-left, antiquark-right order on either cut. -/
abbrev vertexInterference {nf : ℕ} (f : Fin nf) (left : Bool) : CutGraph nf :=
  let base := vertexCorrLeft f
  if left then base else
    ⟨{ base.g with field := fun h => (base.g.field h).dual }, fun v => v == 0 || !base.side v⟩

/-- **[G.37.V6.check.k0]** Both triangle orientations are admissible DIS graphs
with the prescribed quark-target pair. -/
theorem vertexInterference_admissible {nf : ℕ} (f : Fin nf) (left : Bool) :
    (vertexInterference f left).IsDIS ∧ partonicTreeLegs (vertexInterference f left) (.quark f) := by
  cases left
  · dsimp only [vertexInterference, Bool.false_eq_true, ite_false]
    have H := vertexCorrLeft_isDIS f
    constructor
    · refine ⟨⟨H.wf.no_external, ?_, H.wf.no_target_selfloop, ?_, H.wf.ct_pos, H.wf.connected⟩,
        H.one_target, ?_, H.no_eikonal, H.no_pdfOp, ?_, ?_, ?_, H.photon_reach⟩
      · intro i
        fin_cases i <;> rfl
      · intro v sig hs
        fin_cases v <;> cases hs <;> apply Or.inl
        all_goals
          first
          | change ({.antiquark f, .quark f} : Multiset (FieldKind nf)) = _
            exact Multiset.cons_swap _ _ _
          | change ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _
            exact Multiset.cons_swap _ _ _
      · refine ⟨f, f, (2 : Fin 5), (1 : Fin 5), ?_, rfl, rfl, rfl, rfl, ?_⟩
        · intro h; cases h
        · intro v f' hv
          fin_cases v <;> simp_all
      · intro h _
        fin_cases h <;> trivial
      · intro v hv
        fin_cases v <;> simp_all
      · intro v hv s
        fin_cases v <;> simp at hv
        cases s <;> first
        | exact ⟨(4 : Fin 12), rfl, rfl⟩
        | exact ⟨(2 : Fin 12), rfl, rfl⟩
    · change ({(.antiquark f, false), (.quark f, true)} : Multiset (FieldKind nf × Bool)) = _
      exact Multiset.cons_swap _ _ _
  · exact ⟨vertexCorrLeft_isDIS f, rfl⟩

/-- **[G.37.V6.check.k2]** (TODO) The triangle survives amputation and pinning.
Use the canonical `q` path avoiding the region union and determine its hard direction. -/
theorem vertexInterference_route (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (left : Bool) (Q μ : ℝ) (hQ : 0 < Q) :
    let Γ := vertexInterference f left
    ∃ (R : MomentumRouting Γ) (hL hR : Fin Γ.g.nH) (L : FullLoop Γ)
        (j : Fin Γ.g.loops) (c : Fin Γ.g.loops → ℤ),
      let t := disTerm th ct R .F2 Q μ 1 hQ one_pos
      routing Γ = some R ∧
        (externalInsertion R || onShellInsertion t) = false ∧
        externalPoint R t.kin.q = some (hL, hR, L) ∧ hardShape R = .one j c := by
  sorry

/-- **[G.37.V6.check.k3]** (TODO) Evaluate the pinned vertex integrand.
Match its finite-regulator pole slopes and numerator to [LF.20], then match the
radial integrand after taking the boundary value to [G.37.V2]. -/
theorem vertexInterference_kernel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf)
    (left : Bool) (Q μ : ℝ) (ε : ℂ) (hQ : 0 < Q) (hμ : 0 < μ)
    (hGauge : th.gaugeParam = 1) (hε : ε ≠ 0) (hNorm : ‖ε‖ < 1 / 2)
    (R : MomentumRouting (vertexInterference f left)) (L : FullLoop (vertexInterference f left))
    (hL hR : Fin (vertexInterference f left).g.nH)
    (j : Fin (vertexInterference f left).g.loops)
    (c : Fin (vertexInterference f left).g.loops → ℤ)
    (hroute : routing (vertexInterference f left) = some R)
    (hshape : hardShape R = .one j c)
    (hpoint : externalPoint R (disTerm th ct R .F2 Q μ 1 hQ one_pos).kin.q = some (hL, hR, L)) :
    let Γ := vertexInterference f left
    let t := disTerm th ct R .F2 Q μ 1 hQ one_pos
    let F := fun e => PartonicV.vertexFormFactor radialDimReg μ (Q ^ 2) e
    (disEndpoint radialDimReg t L ε).delta =
      (partonicTreeDelta Γ
        ((th.charge f : ℂ) ^ 2 * (if left then F ε else star (F (star ε))))).delta := by
  sorry

end DISFact.PartonicEval
