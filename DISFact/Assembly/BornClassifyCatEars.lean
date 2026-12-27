import DISFact.Assembly.AssemblyBornClassify
import DISFact.Assembly.UVCancelCatEarsPower

/-!
# [H.B1.h80] Classification of the order-zero DIS graphs

Step 3 of the plan for [H.B1] (B130). The vertices are the target and one current on each side of
the cut. Each current has a quark and an antiquark half-edge, at least one of them on a target line
(`target_cut` [G.20]). If the other one of a current is on a target line as well, the graph is a
two-flavour cat's ears [R.15a.3.E.h2v2]; if not, it joins the two currents and the graph is a Born handbag.
-/

namespace DISFact

open _root_.DISFact.GE CtGraphs
open private born_vertex_kind born_current_partner born_labellings_of_targetLegs
  from DISFact.Assembly.AssemblyBornClassify

variable {nf : ℕ}

/-- **[H.B1.h82]** The quark and the antiquark half-edge of a current whose lines all end at the
target vertex `u`. -/
theorem born_current_pair {Γ : CutGraph nf} {f : Fin nf} {u v : Fin Γ.g.nV} {x c : Fin Γ.g.nH}
    (hx : Γ.g.vtx x = v) (hc : Γ.g.vtx c = v) (hne : c ≠ x)
    (hf : Γ.g.field c = (Γ.g.field x).dual) (hall : ∀ z, Γ.g.vtx z = v → z = x ∨ z = c)
    (hF : Γ.g.field x = .quark f ∨ Γ.g.field x = .antiquark f)
    (hxu : Γ.g.vtx (Γ.g.pair x) = u) (hcu : Γ.g.vtx (Γ.g.pair c) = u) :
    ∃ a b, Γ.g.vtx a = v ∧ Γ.g.vtx b = v ∧ a ≠ b ∧ Γ.g.field a = .quark f ∧
      Γ.g.field b = .antiquark f ∧ (∀ z, Γ.g.vtx z = v → z = a ∨ z = b) ∧
      Γ.g.vtx (Γ.g.pair a) = u ∧ Γ.g.vtx (Γ.g.pair b) = u := by
  rcases hF with h | h
  · exact ⟨x, c, hx, hc, hne.symm, h, by rw [hf, h]; rfl, hall, hxu, hcu⟩
  · exact ⟨c, x, hc, hx, hne, by rw [hf, h]; rfl, h, fun z hz => (hall z hz).symm, hcu, hxu⟩

/-- **[H.B1.h80] Classification of the order-zero DIS graphs**: a labelling of a Born handbag
(quark or antiquark) or of a two-flavour cat's ears [R.15a.3.E.h2v2]. -/
theorem mem_disGraphs_zero {nf : ℕ} {Γ : CutGraph nf} (hΓ : Γ ∈ disGraphs nf 0) :
    (∃ f, Γ ∈ labellings (handbag f) ∨ Γ ∈ labellings (antiHandbagB f)) ∨
      ∃ f g, Γ ∈ labellings (catEarsFG f g) := by
  classical
  simp only [disGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hΓ
  obtain ⟨hD, h0⟩ := hΓ
  obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hD.one_target
  have ht (w : Fin Γ.g.nV) : Γ.g.kind w = .target ↔ w = u := by
    have : w ∈ Γ.verticesOfKind .target ↔ w ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have hut := (ht u).2 rfl
  have hus := hD.target_side u hut
  obtain ⟨f, g, p, q, hpq, hp, hq, hps, hqs, hcurr⟩ := hD.currents
  have hcurrent {v : Fin Γ.g.nV} {j : Fin nf}
      (hv : (Γ.g.kind v).photonFlavor = some j) : Γ.g.kind v = .current j := by
    rcases born_vertex_kind hD h0 v with h | ⟨k, h⟩
    · simp [h, VertexKind.photonFlavor] at hv
    · simpa [h, VertexKind.photonFlavor] using hv
  have kp := hcurrent hp
  have kq := hcurrent hq
  have hup : u ≠ p := by rintro rfl; rw [hut] at kp; cases kp
  have huq : u ≠ q := by rintro rfl; rw [hut] at kq; cases kq
  have cover (w : Fin Γ.g.nV) : w = u ∨ w = p ∨ w = q := by
    rcases born_vertex_kind hD h0 w with h | ⟨j, h⟩
    · exact .inl ((ht w).1 h)
    · exact .inr (hcurr w j (by rw [h]; rfl))
  have pinv := Γ.g.pair_invol
  have pinj : Function.Injective Γ.g.pair := Function.Involutive.injective pinv
  have hloop (e : Fin Γ.g.nH) (he : Γ.g.vtx e = u) : Γ.g.vtx (Γ.g.pair e) ≠ u := fun h =>
    hD.wf.no_target_selfloop e ((ht _).2 he) ((ht _).2 h)
  have hsp (e : Fin Γ.g.nH) (he : Γ.g.vtx e = u) (hs : Γ.side (Γ.g.vtx (Γ.g.pair e)) = true) :
      Γ.g.vtx (Γ.g.pair e) = p := by
    rcases cover (Γ.g.vtx (Γ.g.pair e)) with h | h | h
    · exact absurd h (hloop e he)
    · exact h
    · simp [h, hqs] at hs
  have hsq (e : Fin Γ.g.nH) (he : Γ.g.vtx e = u) (hs : Γ.side (Γ.g.vtx (Γ.g.pair e)) = false) :
      Γ.g.vtx (Γ.g.pair e) = q := by
    rcases cover (Γ.g.vtx (Γ.g.pair e)) with h | h | h
    · exact absurd h (hloop e he)
    · simp [h, hps] at hs
    · exact h
  obtain ⟨a, hva, hsa⟩ := hD.target_cut u hut true
  obtain ⟨b, hvb, hsb⟩ := hD.target_cut u hut false
  have hpa := hsp a hva hsa
  have hpb := hsq b hvb hsb
  obtain ⟨c, hc, hca, hcf, hcp, hfp⟩ := born_current_partner hD (Γ.g.pair a) (hpa ▸ kp)
  obtain ⟨d, hd, hdb, hdf, hdq, hfq⟩ := born_current_partner hD (Γ.g.pair b) (hpb ▸ kq)
  rw [hpa] at hc hcp
  rw [hpb] at hd hdq
  -- the free half-edges `c`, `d` of the two currents end at the target together
  have hcd : Γ.g.vtx (Γ.g.pair c) = u ↔ Γ.g.vtx (Γ.g.pair d) = u := by
    constructor
    · intro h
      rcases cover (Γ.g.vtx (Γ.g.pair d)) with h' | h' | h'
      · exact h'
      · rcases hcp _ h' with e | e
        · rw [pinj e, hva] at hd
          exact absurd hd huq
        · rw [← e, pinv, hd] at h
          exact absurd h.symm huq
      · rcases hdq _ h' with e | e
        · rw [pinj e, hvb] at hd
          exact absurd hd huq
        · exact absurd e (hD.wf.no_external d)
    · intro h
      rcases cover (Γ.g.vtx (Γ.g.pair c)) with h' | h' | h'
      · exact h'
      · rcases hcp _ h' with e | e
        · rw [pinj e, hva] at hc
          exact absurd hc hup
        · exact absurd e (hD.wf.no_external c)
      · rcases hdq _ h' with e | e
        · rw [pinj e, hvb] at hc
          exact absurd hc hup
        · rw [← e, pinv, hc] at h
          exact absurd h.symm hup
  by_cases hcu : Γ.g.vtx (Γ.g.pair c) = u
  swap
  · -- one target line on each side: a Born handbag
    left
    refine born_labellings_of_targetLegs hD h0 fun s => ?_
    cases s
    · refine Finset.card_eq_one.mpr ⟨b, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by simp [CutGraph.targetLegs, ht, hvb, hsb], fun z hz => ?_⟩⟩
      simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and, ht] at hz
      rcases hdq _ (hsq z hz.1 hz.2) with e | e
      · exact pinj e
      · exact absurd (hcd.2 (by rw [← e, pinv]; exact hz.1)) hcu
    · refine Finset.card_eq_one.mpr ⟨a, Finset.eq_singleton_iff_unique_mem.mpr
        ⟨by simp [CutGraph.targetLegs, ht, hva, hsa], fun z hz => ?_⟩⟩
      simp only [CutGraph.targetLegs, Finset.mem_filter, Finset.mem_univ, true_and, ht] at hz
      rcases hcp _ (hsp z hz.1 hz.2) with e | e
      · exact pinj e
      · exact absurd (by rw [← e, pinv]; exact hz.1) hcu
  right
  obtain ⟨a₁, b₁, va₁, vb₁, n₁, fa₁, fb₁, h₁, ua₁, ub₁⟩ := born_current_pair (u := u) hpa hc hca hcf hcp
    hfp (by rw [pinv]; exact hva) hcu
  obtain ⟨a₂, b₂, va₂, vb₂, n₂, fa₂, fb₂, h₂, ua₂, ub₂⟩ := born_current_pair (u := u) hpb hd hdb hdf hdq
    hfq (by rw [pinv]; exact hvb) (hcd.1 hcu)
  refine ⟨f, g, ?_⟩
  let V : Fin 3 → Fin Γ.g.nV := ![u, p, q]
  let H : Fin 8 → Fin Γ.g.nH :=
    ![Γ.g.pair b₁, Γ.g.pair a₁, Γ.g.pair b₂, Γ.g.pair a₂, a₁, b₁, a₂, b₂]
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
    · have m1 : a₁ ≠ a₂ := fun h => hpq (by rw [← va₁, h, va₂])
      have m2 : a₁ ≠ b₂ := fun h => hpq (by rw [← va₁, h, vb₂])
      have m3 : b₁ ≠ a₂ := fun h => hpq (by rw [← vb₁, h, va₂])
      have m4 : b₁ ≠ b₂ := fun h => hpq (by rw [← vb₁, h, vb₂])
      fin_cases i <;> fin_cases j <;>
        simp [H, pinj.eq_iff, n₁, n₂, n₁.symm, n₂.symm, m1, m2, m3, m4, m1.symm, m2.symm, m3.symm,
          m4.symm] at hij ⊢ <;>
        (have h := congrArg Γ.g.vtx hij
         simp only [va₁, vb₁, va₂, vb₂, ua₁, ub₁, ua₂, ub₂] at h
         first
         | exact hup h | exact huq h | exact hup h.symm | exact huq h.symm)
    · rcases cover (Γ.g.vtx x) with h | h | h
      · have hx := pinv x
        rcases cover (Γ.g.vtx (Γ.g.pair x)) with h' | h' | h'
        · exact absurd h' (hloop x h)
        · rcases h₁ _ h' with e | e <;> rw [e] at hx
          exacts [⟨1, hx⟩, ⟨0, hx⟩]
        · rcases h₂ _ h' with e | e <;> rw [e] at hx
          exacts [⟨3, hx⟩, ⟨2, hx⟩]
      · rcases h₁ x h with rfl | rfl
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩]
      · rcases h₂ x h with rfl | rfl
        exacts [⟨6, rfl⟩, ⟨7, rfl⟩]
  exact mem_labellings_of_bijective V H hV hH
    (fun h => by fin_cases h <;> simp [H, V, va₁, vb₁, va₂, vb₂, ua₁, ub₁, ua₂, ub₂])
    (fun v => by fin_cases v <;> simp [V, hut, kp, kq])
    (fun h => by fin_cases h <;> simp [H, pinv])
    (fun h => by fin_cases h <;> simp [H, hD.wf.dual, fa₁, fb₁, fa₂, fb₂, FieldKind.dual])
    (fun v => by fin_cases v <;> simp [V, hus, hps, hqs])

end DISFact
