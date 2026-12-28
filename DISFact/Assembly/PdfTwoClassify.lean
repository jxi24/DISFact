import DISFact.Assembly.PdfTwoVanish
import DISFact.Assembly.PdfTwoPattern
import DISFact.Assembly.OrderTwoLadder

/-!
# [P4.h10.c] Classification of the order-two PDF graphs in the scope of the evaluator

A quark or antiquark PDF graph of order two for which the quark chain [GE.E32] exists has one of the patterns
[P4.h10.c.d17]. Graphs with the same pattern and the same sides are relabellings of each other.
-/

namespace DISFact

namespace PdfTwo

open CutGraph DISFact.GE OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Frames -/

/-- **[P4.h10.c.d30]** The quark species along the flow of the operator (`anti`: antiquark operator). -/
def qf (anti : Bool) (g : Fin nf) : FieldKind nf := if anti then .antiquark g else .quark g

/-- **[P4.h10.c.d31]** Kind of an order-one vertex: `eikonalG`, or `qqg` with its flavour. -/
def iKind : Option (Fin nf) → VertexKind nf
  | none => .eikonalG
  | some g => .qqg g

/-- **[P4.h10.c.d32]** First leg of an order-one vertex. -/
def leg1 (anti : Bool) : Option (Fin nf) → FieldKind nf
  | none => .eikonal
  | some g => qf anti g

/-- **[P4.h10.c.d33]** Second leg of an order-one vertex. -/
def leg2 (anti : Bool) : Option (Fin nf) → FieldKind nf
  | none => .eikonal
  | some g => (qf anti g).dual

/-- **[P4.h10.c.d34]** Species of the numbered half-edges [P4.h10.c.d2]. -/
def nfield (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) : Fin 10 → FieldKind nf :=
  ![(qf anti f).dual, .eikonal, qf anti f, .eikonal, leg1 anti K0, leg2 anti K0, .gluon, leg1 anti K1,
    leg2 anti K1, .gluon]

/-- **[P4.h10.c.d35]** Kinds of the numbered vertices. -/
def nkind (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) : Fin 5 → VertexKind nf :=
  ![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), iKind K0, iKind K1]

/-- **[P4.h10.c.d36] Frame:** a numbering of the vertices and of the half-edges off the target. -/
structure Frame (Γ : CutGraph nf) (f : Fin nf) (anti : Bool) (V : Fin 5 → Fin Γ.g.nV) (N : Fin 10 → Fin Γ.g.nH)
    (K0 K1 : Option (Fin nf)) (s0 s1 : Bool) : Prop where
  bij : Function.Bijective V
  kind : ∀ i, Γ.g.kind (V i) = nkind f anti K0 K1 i
  side : ∀ i, Γ.side (V i) = sdv s0 s1 i
  inj : Function.Injective N
  vtx : ∀ i, Γ.g.vtx (N i) = V (nvtx i)
  cover : ∀ h, Γ.g.kind (Γ.g.vtx h) ≠ .target → ∃ i, h = N i
  field : ∀ i, Γ.g.field (N i) = nfield f anti K0 K1 i

/-- **[P4.h10.c.d37a]** Exchange of the two order-one vertices, on vertices. -/
def vexch (c : Bool) : Equiv.Perm (Fin 5) := bif c then Equiv.swap 3 4 else Equiv.refl (Fin 5)

/-- **[P4.h10.c.d37]** The graph has the pattern `P` in the numbering. -/
structure HasPat (Γ : CutGraph nf) (V : Fin 5 → Fin Γ.g.nV) (N : Fin 10 → Fin Γ.g.nH) (P : Pat) : Prop where
  some : ∀ i j, P i = some j → Γ.g.pair (N i) = N j
  none : ∀ i, P i = none → Γ.g.vtx (Γ.g.pair (N i)) = V 0

/-- **[P4.h10.c.f1]** Only the vertex `0` is the target. -/
theorem nkind_eq_target (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) (i : Fin 5) :
    nkind f anti K0 K1 i = .target ↔ i = 0 := by
  fin_cases i <;> cases K0 <;> cases K1 <;> simp [nkind, iKind]

/-- **[P4.h10.c.f2]** No numbered half-edge is at the target. -/
theorem nvtx_ne_zero : ∀ i, nvtx i ≠ 0 := by decide

/-- **[P4.h10.c.d38]** Species code [P4.h10.c.d3] of a species. -/
def fsp (anti : Bool) : FieldKind nf → Fin 4
  | .quark _ => bif anti then 1 else 0
  | .antiquark _ => bif anti then 0 else 1
  | .eikonal => 2
  | _ => 3

/-- **[P4.h10.c.f3]** Code of the dual species. -/
theorem fsp_dual (anti : Bool) (φ : FieldKind nf) : fsp anti φ.dual = dsp (fsp anti φ) := by
  cases φ <;> cases anti <;> rfl

/-- **[P4.h10.c.f4]** Codes of the numbered half-edges. -/
theorem fsp_nfield (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) (i : Fin 10) :
    fsp anti (nfield f anti K0 K1 i) = nsp K0.isNone K1.isNone i := by
  cases anti <;> cases K0 <;> cases K1 <;> fin_cases i <;> rfl

/-- **[P4.h10.c.f5]** Code `2` is the Wilson line. -/
theorem fsp_eq_two {anti : Bool} {φ : FieldKind nf} : fsp anti φ = 2 ↔ φ = .eikonal := by
  cases φ <;> cases anti <;> simp [fsp]

namespace Frame

variable {f : Fin nf} {anti : Bool} {V : Fin 5 → Fin Γ.g.nV} {N : Fin 10 → Fin Γ.g.nH} {K0 K1 : Option (Fin nf)}
  {s0 s1 : Bool} {P : Pat}

/-- **[P4.h10.c.f6]** A numbered vertex is the target only for the number `0`. -/
theorem target_iff (F : Frame Γ f anti V N K0 K1 s0 s1) (i : Fin 5) : Γ.g.kind (V i) = .target ↔ i = 0 := by
  rw [F.kind, nkind_eq_target]

/-- **[P4.h10.c.f7]** Numbered half-edges are off the target. -/
theorem not_target (F : Frame Γ f anti V N K0 K1 s0 s1) (i : Fin 10) : Γ.g.kind (Γ.g.vtx (N i)) ≠ .target := by
  rw [F.vtx, Ne, F.target_iff]; exact nvtx_ne_zero i

/-- **[P4.h10.c.f8]** The target is the vertex `0`. -/
theorem eq_zero (F : Frame Γ f anti V N K0 K1 s0 s1) {v : Fin Γ.g.nV} (hv : Γ.g.kind v = .target) : v = V 0 := by
  obtain ⟨k, rfl⟩ := F.bij.2 v
  rw [(F.target_iff k).1 hv]

/-- **[P4.h10.c.f9]** Species codes of the half-edges. -/
theorem code (F : Frame Γ f anti V N K0 K1 s0 s1) (i : Fin 10) :
    fsp anti (Γ.g.field (N i)) = nsp K0.isNone K1.isNone i := by
  rw [F.field, fsp_nfield]

/-- **[P4.h10.c.f10]** The vertex at the other end. -/
theorem pvtx (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) (i : Fin 10) :
    Γ.g.vtx (Γ.g.pair (N i)) = V (pv P i) := by
  unfold pv
  cases h : P i with
  | none => exact H.none i h
  | some j => rw [H.some i j h, F.vtx]

/-- **[P4.h10.c.f11]** The half-edges at the vertex `k ≠ 0`. -/
theorem at_vtx (F : Frame Γ f anti V N K0 K1 s0 s1) {h : Fin Γ.g.nH} {k : Fin 5} (hh : Γ.g.vtx h = V k)
    (hk : k ≠ 0) : ∃ i, h = N i ∧ nvtx i = k := by
  obtain ⟨i, rfl⟩ := F.cover h (by rw [hh, Ne, F.target_iff]; exact hk)
  exact ⟨i, rfl, F.bij.1 (by rw [← F.vtx, hh])⟩

/-- **[P4.h10.c.f12]** Every frame of a well-formed graph has a pattern. -/
theorem exists_pat (F : Frame Γ f anti V N K0 K1 s0 s1) : ∃ P, HasPat Γ V N P := by
  classical
  refine ⟨fun i => if h : ∃ j, Γ.g.pair (N i) = N j then some h.choose else none, fun i j h => ?_, fun i h => ?_⟩
  · split_ifs at h with h'
    rw [← Option.some.inj h]; exact h'.choose_spec
  · split_ifs at h with h'
    refine F.eq_zero ?_
    by_contra hn
    exact h' (F.cover _ hn)

/-- **[P4.h10.c.f13]** The pattern is an involution. -/
theorem symm (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) (i k : Fin 10) :
    P k = some i ↔ P i = some k := by
  have key : ∀ i k, P k = some i → P i = some k := by
    intro i k h
    have h1 : Γ.g.pair (N i) = N k := by rw [← H.some k i h, Γ.g.pair_invol]
    cases h2 : P i with
    | none => 
      have := H.none i h2
      rw [h1, F.vtx] at this
      exact absurd (F.bij.1 this) (nvtx_ne_zero k)
    | some j => rw [F.inj ((H.some i j h2).symm.trans h1)]
  exact ⟨key i k, key k i⟩

/-- **[P4.h10.c.f14]** Species of partners. -/
theorem partner_ok (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) {a : Parton nf} (hP : Γ.IsPDF a)
    (i : Fin 10) : st K0.isNone K1.isNone i (P i) = true := by
  cases h : P i with
  | none =>
    refine decide_eq_true fun h2 => ?_
    rw [← F.code, fsp_eq_two] at h2
    refine pdf_eikonal_not_target hP (h := Γ.g.pair (N i)) (by rw [hP.wf.dual, h2]; rfl) ?_
    rw [H.none i h, F.target_iff]
  | some j =>
    refine decide_eq_true ⟨?_, fun hj => ?_⟩
    · rw [← F.code, ← F.code, ← H.some i j h, hP.wf.dual, fsp_dual]
    · subst hj; exact hP.wf.no_external _ (H.some j j h)

/-- **[P4.h10.c.f15]** Cut Wilson lines in the pattern. -/
theorem cutE_iff (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) {a : Parton nf} (hP : Γ.IsPDF a)
    (i : Fin 10) : CutE K0.isNone K1.isNone s0 s1 P i ↔ Γ.IsCutEikonal (N i) := by
  unfold CutE CutGraph.IsCutEikonal CutGraph.IsCut
  rw [← F.code, fsp_eq_two, F.pvtx H, F.vtx, F.side, F.side]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨by rw [← F.vtx]; exact F.not_target i, ?_, h2⟩, h1⟩
    rw [← F.pvtx H]
    exact pdf_eikonal_not_target hP (by rw [hP.wf.dual, h1]; rfl)
  · rintro ⟨⟨-, -, h2⟩, h1⟩; exact ⟨h1, h2⟩

end Frame

/-! ### The conditions on the pattern -/

/-- **[P4.h10.c.g1]** What the existence of the quark chain [GE.E32] says about the graph. -/
theorem pdfChain_spec {t : Term Γ} (h : pdfChain t ≠ none) :
    ∃ h0 g0 : Fin Γ.g.nH, Γ.g.kind (Γ.g.vtx h0) = .target ∧ (∃ g, Γ.g.field h0 = .quark g) ∧
      (∃ b, Γ.g.kind (Γ.g.vtx g0) = .pdfOp b) ∧
      ∀ v, Γ.g.kind v = .target ∨ (∃ b, Γ.g.kind v = .pdfOp b) ∨ Γ.g.kind v = .eikonalG ∨
        ((∃ g, Γ.g.kind v = .qqg g) ∧
          ∃ e, (e ∈ walkQuark Γ.g.nH h0 ∨ e ∈ walkQuark Γ.g.nH g0) ∧ Γ.g.vtx e = v) := by
  have hop : ∀ v : Fin Γ.g.nV, isPdfOp v = true → ∃ b, Γ.g.kind v = .pdfOp b := by
    intro v hv
    unfold isPdfOp at hv
    split at hv
    · exact ⟨_, by assumption⟩
    · cases hv
  unfold pdfChain at h
  dsimp only at h
  split at h
  · rename_i a ξ vT hk hvT
    split at h
    · rename_i s h0 hs hh0
      split at h
      · rename_i v2 hv2
        split at h
        · rename_i g0 hg0
          split_ifs at h with hc
          · have hall := (Bool.and_eq_true _ _ ▸ hc).2
            rw [List.all_eq_true] at hall
            have e0 : Γ.g.vtx h0 = vT := by simpa [hList] using List.mem_of_find?_eq_some hh0
            have e1 : Γ.g.vtx g0 = v2 := by simpa [hList] using List.mem_of_find?_eq_some hg0
            refine ⟨h0, g0, ?_, ?_, ?_, fun v => ?_⟩
            · rw [e0]; simpa using List.find?_some hvT
            · have := List.find?_some hh0
              split at this
              · exact ⟨_, by assumption⟩
              · cases this
            · rw [e1]; exact hop _ (List.mem_filter.1 (List.mem_of_find?_eq_some hv2)).2
            · have hv := hall v (List.mem_finRange v)
              rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.and_eq_true] at hv
              rcases hv with ((hv | hv) | hv) | ⟨hv, hv'⟩
              · exact .inl (eq_of_beq hv)
              · exact .inr (.inl (hop _ hv))
              · exact .inr (.inr (.inl (eq_of_beq hv)))
              · refine .inr (.inr (.inr ⟨?_, ?_⟩))
                · split at hv'
                  · exact ⟨_, by assumption⟩
                  · cases hv'
                · obtain ⟨e, he, hev⟩ := List.any_eq_true.1 hv
                  exact ⟨e, List.mem_append.1 (by simpa using he), eq_of_beq hev⟩
          · exact absurd rfl h
        · exact absurd rfl h
      · exact absurd rfl h
    · exact absurd rfl h
  · exact absurd rfl h

namespace Frame

variable {f : Fin nf} {anti : Bool} {V : Fin 5 → Fin Γ.g.nV} {N : Fin 10 → Fin Γ.g.nH} {K0 K1 : Option (Fin nf)}
  {s0 s1 : Bool} {P : Pat}

/-- **[P4.h10.c.g2]** Quark-like half-edges have the codes `0`, `1`. -/
theorem code_quark (anti : Bool) {φ : FieldKind nf} {g : Fin nf} (h : φ = .quark g ∨ φ = .antiquark g) :
    fsp anti φ ≠ 2 ∧ fsp anti φ ≠ 3 := by
  rcases h with rfl | rfl <;> cases anti <;> simp [fsp]

/-- **[P4.h10.c.g3]** The chain gives the target a quark leg. -/
theorem cLeg (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) (hwf : Γ.g.WellFormed) {h0 : Fin Γ.g.nH}
    (ht : Γ.g.kind (Γ.g.vtx h0) = .target) {g : Fin nf} (hf : Γ.g.field h0 = .quark g) :
    CLeg K0.isNone K1.isNone P := by
  obtain ⟨i, hi⟩ := F.cover _ (hwf.no_target_selfloop h0 ht)
  have hc := code_quark anti (φ := Γ.g.field (N i)) (g := g) (.inr (by rw [← hi, hwf.dual, hf]; rfl))
  rw [F.code] at hc
  refine ⟨i, ?_, hc⟩
  cases h : P i with
  | none => rfl
  | some j =>
    have := H.some i j h
    rw [← hi, Γ.g.pair_invol] at this
    exact absurd (this ▸ ht) (F.not_target j)

/-- **[P4.h10.c.g4]** The chain passes through every `qqg` vertex, so there is no closed quark line. -/
theorem cLoop (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) (hwf : Γ.g.WellFormed) {t : Term Γ}
    (hc : pdfChain t ≠ none) : CLoop K0.isNone K1.isNone P := by
  intro z3 z4 hz hz3 hz4 hcl
  obtain ⟨h0, g0, ht, -, ⟨b, hb⟩, hall⟩ := pdfChain_spec hc
  have hk : ∀ k, vset z3 z4 k = true → ∃ g, Γ.g.kind (V k) = .qqg g := by
    intro k hk
    rw [F.kind]
    fin_cases k
    · cases hk
    · cases hk
    · cases hk
    · have := hz3 hk
      cases K0 with
      | none => cases this
      | some g => exact ⟨g, rfl⟩
    · have := hz4 hk
      cases K1 with
      | none => cases this
      | some g => exact ⟨g, rfl⟩
  obtain ⟨k, hkz⟩ : ∃ k, vset z3 z4 k = true := by
    rcases hz with h | h
    · exact ⟨3, h⟩
    · exact ⟨4, h⟩
  have hC : ∀ h g, Γ.g.field h = .quark g →
      (Γ.g.kind (Γ.g.vtx h) = .target ∨ ¬ ∃ k, Γ.g.vtx h = V k ∧ vset z3 z4 k = true) →
      Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target ∨ ¬ ∃ k, Γ.g.vtx (Γ.g.pair h) = V k ∧ vset z3 z4 k = true := by
    intro h g hg hh
    refine .inr ?_
    rintro ⟨k, hk1, hk2⟩
    have hk0 : k ≠ 0 := by rintro rfl; cases hk2
    obtain ⟨i, hi, rfl⟩ := F.at_vtx hk1 hk0
    have hcode := code_quark anti (φ := Γ.g.field (N i)) (g := g) (.inr (by rw [← hi, hwf.dual, hg]; rfl))
    rw [F.code] at hcode
    have h1 := hcl i hcode.1 hcode.2
    rw [hk2] at h1
    have h2 : Γ.g.vtx h = V (pv P i) := by rw [← F.pvtx H, ← hi, Γ.g.pair_invol]
    rcases hh with hh | hh
    · obtain ⟨g', hg'⟩ := hk _ h1.symm
      rw [h2, hg'] at hh; cases hh
    · exact hh ⟨_, h2, h1.symm⟩
  obtain ⟨g, hg⟩ := hk k hkz
  rcases hall (V k) with h | ⟨b', h⟩ | h | ⟨-, e, he, hev⟩
  · rw [hg] at h; cases h
  · rw [hg] at h; cases h
  · rw [hg] at h; cases h
  · rcases he with he | he
    · exact walkQuark_mem (fun w => ¬ ∃ k, w = V k ∧ vset z3 z4 k = true) hC _ h0 (.inl ht) e he ⟨k, hev, hkz⟩
    · refine walkQuark_mem (fun w => ¬ ∃ k, w = V k ∧ vset z3 z4 k = true) hC _ g0 (.inr ?_) e he ⟨k, hev, hkz⟩
      rintro ⟨k', h1, h2⟩
      obtain ⟨g', hg'⟩ := hk k' h2
      rw [h1, hg'] at hb; cases hb

/-- **[P4.h10.c.g5]** No correction on a target leg, in the pattern. -/
theorem cCorr (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) (hn : Γ.NoTargetLegCorrection) :
    CCorr K0.isNone K1.isNone P := by
  classical
  intro z3 z4 hz hz3 hz4 hj ⟨i₀, hi₀, hi₀'⟩ hone
  have hk : ∀ k, vset z3 z4 k = true → Γ.LegVertexOK (V k) := by
    intro k hk
    unfold CutGraph.LegVertexOK
    rw [F.kind]
    fin_cases k
    · cases hk
    · cases hk
    · cases hk
    · have := hz3 hk
      cases K0 with
      | none => cases this
      | some g => simp [nkind, iKind, VertexKind.photonFlavor]
    · have := hz4 hk
      cases K1 with
      | none => cases this
      | some g => simp [nkind, iKind, VertexKind.photonFlavor]
  let X : Finset (Fin Γ.g.nV) := (Finset.univ.filter fun k => vset z3 z4 k = true).image V
  have hX : ∀ k, V k ∈ X ↔ vset z3 z4 k = true := by
    intro k
    simp only [X, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨k', h1, h2⟩ => F.bij.1 h2 ▸ h1, fun h => ⟨k, h, rfl⟩⟩
  have hX' : ∀ v ∈ X, ∃ k, v = V k ∧ vset z3 z4 k = true := by
    intro v hv
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨k, rfl, (Finset.mem_filter.1 hk).2⟩
  refine hn X ⟨fun v hv => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k, rfl, h⟩ := hX' v hv
    exact hk k h
  · have hk34 : ∀ k, vset z3 z4 k = true → k = 3 ∨ k = 4 := by
      intro k hk; fin_cases k <;> simp_all [vset]
    cases h4 : z4 with
    | false =>
      have h3 : z3 = true := hz.resolve_right (by rw [h4]; simp)
      refine ⟨V 3, (hX 3).2 h3, fun v hv => ?_⟩
      obtain ⟨k, rfl, h⟩ := hX' v hv
      rcases hk34 k h with rfl | rfl
      · exact .refl
      · exact absurd (show z4 = true from h) (by rw [h4]; simp)
    | true =>
      refine ⟨V 4, (hX 4).2 h4, fun v hv => ?_⟩
      obtain ⟨k, rfl, h⟩ := hX' v hv
      rcases hk34 k h with rfl | rfl
      · obtain ⟨i, h1, h2⟩ := hj h h4
        exact .single ⟨(hX 3).2 h, (hX 4).2 h4, N i, by rw [F.vtx, h1], by rw [F.pvtx H, h2]⟩
      · exact .refl
  · exact ⟨N i₀, by rw [F.vtx]; exact (hX _).2 hi₀, by rw [H.none _ hi₀', F.target_iff]⟩
  · have key : ∀ h, (Γ.g.vtx h ∈ X ∧ Γ.g.vtx (Γ.g.pair h) ∉ X ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target) →
        ∃ i, h = N i ∧ Out z3 z4 P i := by
      rintro h ⟨h1, h2, h3⟩
      obtain ⟨k, hk1, hk2⟩ := hX' _ h1
      obtain ⟨i, rfl, rfl⟩ := F.at_vtx hk1 (by rintro rfl; cases hk2)
      refine ⟨i, rfl, hk2, fun hi => h3 ?_, ?_⟩
      · rw [H.none i hi, F.target_iff]
      · rw [F.pvtx H, hX] at h2
        simpa using h2
    intro h h' hh hh'
    obtain ⟨i, rfl, hi⟩ := key h hh
    obtain ⟨j, rfl, hj⟩ := key h' hh'
    rw [hone i j hi hj]

/-- **[P4.h10.c.g6]** Every vertex reaches the target, in the pattern. -/
theorem cReach (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) {a : Parton nf} (hP : Γ.IsPDF a) :
    CReach K0.isNone K1.isNone s0 s1 P := by
  rintro u1 u2 u3 u4 ⟨k, hk⟩ hcl
  have key : ∀ w, Relation.ReflTransGen (fun a b => ∃ h, Γ.g.vtx h = a ∧ Γ.g.vtx (Γ.g.pair h) = b ∧
      ¬Γ.IsCutEikonal h) (V k) w → ∃ k', w = V k' ∧ uset u1 u2 u3 u4 k' = true := by
    intro w hw
    induction hw with
    | refl => exact ⟨k, rfl, hk⟩
    | tail _ hs ih =>
      obtain ⟨k', rfl, hk'⟩ := ih
      obtain ⟨h, h1, h2, h3⟩ := hs
      obtain ⟨i, rfl, rfl⟩ := F.at_vtx h1 (by rintro rfl; cases hk')
      exact ⟨pv P i, by rw [← h2, F.pvtx H], hcl i hk' fun hc => h3 ((F.cutE_iff H hP i).1 hc)⟩
  obtain ⟨k', h1, h2⟩ := key _ (hP.wilson_reach (V k) (V 0) ((F.target_iff 0).2 rfl))
  rw [← F.bij.1 h1] at h2
  cases h2

/-- **[P4.h10.c.g7]** The Wilson lines, in the pattern. -/
theorem cPath (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) {a : Parton nf} (hP : Γ.IsPDF a) :
    CPath K0.isNone K1.isNone s0 s1 P := by
  intro b4 b5 b7 b8 hcl i hi
  have hE : ∀ i, nsp K0.isNone K1.isNone i = 2 ↔ Γ.g.field (N i) = .eikonal := fun i => by
    rw [← F.code, fsp_eq_two]
  obtain ⟨root, near, stop, hr, hre, hpath, hnear, -, -⟩ := hP.wilson_paths (N i) ((hE i).1 hi)
  have h0 : ∃ m, root = N m ∧ wset b4 b5 b7 b8 m = true ∧ nsp K0.isNone K1.isNone m = 2 := by
    obtain ⟨m, rfl⟩ := F.cover root (by rw [hr]; simp)
    have h2 := (hE m).2 hre
    refine ⟨m, rfl, ?_, h2⟩
    rw [F.vtx, F.kind] at hr
    fin_cases m
    · exact absurd h2 ((by decide : ∀ a b : Bool, nsp a b 0 ≠ 2) _ _)
    · rfl
    · exact absurd h2 ((by decide : ∀ a b : Bool, nsp a b 2 ≠ 2) _ _)
    · rfl
    all_goals exact absurd hr (by cases K0 <;> cases K1 <;> simp [nvtx, nkind, iKind])
  have key : ∃ m, near = N m ∧ wset b4 b5 b7 b8 m = true ∧ nsp K0.isNone K1.isNone m = 2 := by
    clear hnear
    induction hpath with
    | refl => exact h0
    | tail _ hs ih =>
      obtain ⟨m, rfl, hm, hm2⟩ := ih
      obtain ⟨-, h1, h2, h3, h4, h5⟩ := hs
      have hnc : ¬ CutE K0.isNone K1.isNone s0 s1 P m := fun hc => h1 ((F.cutE_iff H hP m).1 hc).1
      cases hj : P m with
      | none =>
        rw [H.none m hj, (F.target_iff 0).2 rfl] at h2; cases h2
      | some j =>
        have hp := H.some m j hj
        rw [hp, F.vtx] at h3 h2
        rw [hp] at h4
        obtain ⟨k', rfl, hk'⟩ := F.at_vtx h3 (nvtx_ne_zero j)
        refine ⟨k', rfl, hcl m hm hm2 hnc j hj ?_ k' hk' (fun h => h4 (by rw [h])) ((hE k').2 h5), (hE k').2 h5⟩
        rw [F.kind] at h2
        have : ∀ v : Fin 5, nkind f anti K0 K1 v = .eikonalG → v = 3 ∨ v = 4 := by
          intro v hv; fin_cases v <;> simp_all [nkind]
        exact this _ h2
  obtain ⟨m, rfl, hm, -⟩ := key
  rcases hnear with h | h
  · rw [← F.inj h]; exact .inl hm
  · right
    cases hj : P i with
    | none =>
      have := H.none i hj
      rw [← h, F.vtx] at this
      exact absurd (F.bij.1 this) (nvtx_ne_zero m)
    | some j =>
      refine ⟨j, rfl, ?_⟩
      rw [F.inj ((H.some i j hj).symm.trans h.symm)]; exact hm

/-! ### Renumbering -/

/-- **[P4.h10.c.g8a]** The renumbering [P4.h10.c.d22] is injective. -/
theorem rho_injective : ∀ c a b : Bool, Function.Injective (rho c a b) := by
  have h : ∀ (c a b : Bool) (i j : Fin 10), rho c a b i = rho c a b j → i = j := by decide +kernel
  exact fun c a b i j => h c a b i j

/-- **[P4.h10.c.g8b]** The renumbering is surjective. -/
theorem rho_surj : ∀ (c a b : Bool) (i : Fin 10), ∃ j, i = rho c a b j := by decide +kernel

/-- **[P4.h10.c.g8c]** The vertices of the renumbered half-edges. -/
theorem nvtx_rho : ∀ (c a b : Bool) (i : Fin 10), nvtx (rho c a b i) = vexch c (nvtx i) := by decide +kernel

/-- **[P4.h10.c.g8e]** The species [P4.h10.c.d34], one by one. -/
theorem nfield_vals (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) :
    nfield f anti K0 K1 0 = (qf anti f).dual ∧
    nfield f anti K0 K1 1 = .eikonal ∧
    nfield f anti K0 K1 2 = qf anti f ∧
    nfield f anti K0 K1 3 = .eikonal ∧
    nfield f anti K0 K1 4 = leg1 anti K0 ∧
    nfield f anti K0 K1 5 = leg2 anti K0 ∧
    nfield f anti K0 K1 6 = .gluon ∧
    nfield f anti K0 K1 7 = leg1 anti K1 ∧
    nfield f anti K0 K1 8 = leg2 anti K1 ∧
    nfield f anti K0 K1 9 = .gluon :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **[P4.h10.c.g8f]** The exchange of the order-one vertices exchanges the species. -/
theorem nfield_exch (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) (j : Fin 10) :
    nfield f anti K0 K1 (exch true j) = nfield f anti K1 K0 j := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := nfield_vals f anti K0 K1
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := nfield_vals f anti K1 K0
  have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := by
    revert j; decide
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show exch true 0 = 0 by decide, a0, b0]
  · rw [show exch true 1 = 1 by decide, a1, b1]
  · rw [show exch true 2 = 2 by decide, a2, b2]
  · rw [show exch true 3 = 3 by decide, a3, b3]
  · rw [show exch true 4 = 7 by decide, a7, b4]
  · rw [show exch true 5 = 8 by decide, a8, b5]
  · rw [show exch true 6 = 9 by decide, a9, b6]
  · rw [show exch true 7 = 4 by decide, a4, b7]
  · rw [show exch true 8 = 5 by decide, a5, b8]
  · rw [show exch true 9 = 6 by decide, a6, b9]

/-- **[P4.h10.c.g8g]** The exchange of the Wilson-line slots keeps the species. -/
theorem nfield_slot (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) (a b : Bool)
    (ha : a = true → K0 = none) (hb : b = true → K1 = none) (i : Fin 10) :
    nfield f anti K0 K1 (slot a b i) = nfield f anti K0 K1 i := by
  obtain ⟨-, -, -, -, a4, a5, -, a7, a8, -⟩ := nfield_vals f anti K0 K1
  have h : ∀ (a b : Bool) (i : Fin 10), slot a b i = i ∨ (a = true ∧ i = 4 ∧ slot a b i = 5) ∨
      (a = true ∧ i = 5 ∧ slot a b i = 4) ∨ (b = true ∧ i = 7 ∧ slot a b i = 8) ∨
      (b = true ∧ i = 8 ∧ slot a b i = 7) := by decide +kernel
  rcases h a b i with h | ⟨h, hi, h'⟩ | ⟨h, hi, h'⟩ | ⟨h, hi, h'⟩ | ⟨h, hi, h'⟩
  · rw [h]
  · rw [h', hi, a4, a5, ha h]; rfl
  · rw [h', hi, a4, a5, ha h]; rfl
  · rw [h', hi, a7, a8, hb h]; rfl
  · rw [h', hi, a7, a8, hb h]; rfl

/-- **[P4.h10.c.g8d]** The species of the renumbered half-edges. -/
theorem nfield_rho (f : Fin nf) (anti : Bool) (K0 K1 : Option (Fin nf)) (c a b : Bool)
    (ha : a = true → K0.isNone = true) (hb : b = true → K1.isNone = true) (hc : c = true → K0.isNone = K1.isNone)
    (i : Fin 10) :
    nfield f anti K0 K1 (rho c a b i) = nfield f anti (bif c then K1 else K0) (bif c then K0 else K1) i := by
  have h0 : ∀ g : Option (Fin nf), g.isNone = true → g = none := fun g h => Option.isNone_iff_eq_none.1 h
  cases c
  · exact nfield_slot f anti K0 K1 a b (fun h => h0 _ (ha h)) (fun h => h0 _ (hb h)) i
  · exact (nfield_exch f anti K0 K1 _).trans (nfield_slot f anti K1 K0 a b
      (fun h => h0 _ ((hc rfl).symm.trans (ha h))) (fun h => h0 _ ((hc rfl).trans (hb h))) i)

/-- **[P4.h10.c.g8]** A frame after the renumbering [P4.h10.c.d22]. -/
theorem reindex (F : Frame Γ f anti V N K0 K1 s0 s1) (c a b : Bool) (hc : c = true → K0.isNone = K1.isNone)
    (ha : a = true → K0.isNone = true) (hb : b = true → K1.isNone = true) :
    Frame Γ f anti (V ∘ vexch c) (N ∘ rho c a b)
      (bif c then K1 else K0) (bif c then K0 else K1) (bif c then s1 else s0) (bif c then s0 else s1) := by
  refine ⟨F.bij.comp (Equiv.bijective _), fun i => ?_, fun i => ?_, F.inj.comp (rho_injective c a b), fun i => ?_,
    fun h hh => ?_, fun i => ?_⟩
  · rw [Function.comp_apply, F.kind]
    cases c <;> fin_cases i <;> rfl
  · rw [Function.comp_apply, F.side]
    cases c <;> fin_cases i <;> rfl
  · rw [Function.comp_apply, F.vtx, nvtx_rho]; rfl
  · obtain ⟨i, rfl⟩ := F.cover h hh
    obtain ⟨j, hj⟩ := rho_surj c a b i
    exact ⟨j, by rw [Function.comp_apply, ← hj]⟩
  · rw [Function.comp_apply, F.field]
    exact nfield_rho f anti K0 K1 c a b ha hb hc i

/-- **[P4.h10.c.g9]** The pattern after the renumbering. -/
theorem _root_.DISFact.PdfTwo.HasPat.reindex (H : HasPat Γ V N P) (c a b : Bool) {Q : Pat}
    (hQ : ∀ i, P (rho c a b i) = (Q i).map (rho c a b)) :
    HasPat Γ (V ∘ vexch c) (N ∘ rho c a b) Q where
  some i j h := H.some _ _ (by rw [hQ, h]; rfl)
  none i h := by
    have h0 : vexch c 0 = 0 := by cases c <;> decide
    rw [Function.comp_apply, Function.comp_apply, h0]
    exact H.none _ (by rw [hQ, h]; rfl)

end Frame

/-! ### Existence of a frame -/

/-- **[P4.h10.c.e1]** The legs of an order-one vertex. -/
theorem exists_legs (hwf : Γ.g.WellFormed) (anti : Bool) {v : Fin Γ.g.nV} {K : Option (Fin nf)}
    (hv : Γ.g.kind v = iKind K) :
    ∃ a b c, Γ.g.vtx a = v ∧ Γ.g.vtx b = v ∧ Γ.g.vtx c = v ∧ Γ.g.field a = leg1 anti K ∧ Γ.g.field b = leg2 anti K ∧
      Γ.g.field c = .gluon ∧ (∀ z, Γ.g.vtx z = v → z = a ∨ z = b ∨ z = c) ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  cases K with
  | none =>
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7⟩ := orderOne_eikonalG_legs hwf hv
    refine ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, ?_, ?_, ?_⟩
    · rintro rfl
      have hcard : (Γ.g.halfEdgesAt v).card = 3 := by
        rcases hwf.signature v {.eikonal, .eikonal, .gluon} (by rw [hv]; rfl) with h | ⟨b, hb, -⟩
        · have := congrArg Multiset.card h; simpa using this
        · rw [hv] at hb; cases hb
      have hle : (Γ.g.halfEdgesAt v).card ≤ ({a, c} : Finset (Fin Γ.g.nH)).card :=
        Finset.card_le_card fun z hz => by
          have := h7 z (by simpa [FGraph.halfEdgesAt] using hz)
          simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have := Finset.card_le_two (a := a) (b := c)
      omega
    · rintro rfl; rw [h4] at h6; cases h6
    · rintro rfl; rw [h5] at h6; cases h6
  | some g =>
    obtain ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7⟩ := orderOne_qqg_legs hwf hv
    have n1 : a ≠ b := by rintro rfl; rw [h4] at h5; cases h5
    have n2 : a ≠ c := by rintro rfl; rw [h4] at h6; cases h6
    have n3 : b ≠ c := by rintro rfl; rw [h5] at h6; cases h6
    cases anti
    · exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, n1, n2, n3⟩
    · exact ⟨b, a, c, h2, h1, h3, h5, h4, h6, fun z hz => by have := h7 z hz; tauto, n1.symm, n3, n2⟩

/-- **[P4.h10.c.e2]** An order-two PDF graph with only `qqg` and `eikonalG` vertices has a frame. -/
theorem exists_frame {f : Fin nf} {anti : Bool} (hP : Γ.IsPDF (ladderParton f anti)) (h2 : Γ.g.gPower = 2)
    (hk : ∀ v, Γ.g.kind v = .target ∨ (∃ b, Γ.g.kind v = .pdfOp b) ∨ ∃ K, Γ.g.kind v = iKind K) :
    ∃ V N K0 K1 s0 s1, Frame Γ f anti V N K0 K1 s0 s1 ∧ (K1.isNone = true → K0.isNone = true) := by
  classical
  obtain ⟨u, hu⟩ := Finset.card_eq_one.1 hP.one_target
  have hut : ∀ v, Γ.g.kind v = .target ↔ v = u := fun v => by
    have : v ∈ Γ.verticesOfKind .target ↔ v ∈ ({u} : Finset _) := by rw [hu]
    simpa [CutGraph.verticesOfKind] using this
  have ku := (hut u).2 rfl
  obtain ⟨p, q, hpq, kp, kq, sp, sq, hops⟩ := hP.ops
  have hi : ∀ v (K : Option (Fin nf)), Γ.g.kind v = iKind K → (Γ.g.kind v).gPower = 1 := by
    intro v K h; rw [h]; cases K <;> rfl
  have hcard : (Finset.univ.filter fun v => (Γ.g.kind v).gPower = 1).card = 2 := by
    rw [Finset.card_filter, ← h2, FGraph.gPower]
    refine Finset.sum_congr rfl fun v _ => ?_
    rcases hk v with h | ⟨b, h⟩ | ⟨K, h⟩
    · rw [h]; rfl
    · rw [h]; rfl
    · rw [hi v K h]; rfl
  obtain ⟨x, y, hxy, hS⟩ := Finset.card_eq_two.1 hcard
  have hSx : ∀ v, (Γ.g.kind v).gPower = 1 ↔ v = x ∨ v = y := fun v => by
    have : v ∈ (Finset.univ.filter fun v => (Γ.g.kind v).gPower = 1) ↔ v ∈ ({x, y} : Finset _) := by rw [hS]
    simpa using this
  have hKK : ∀ v, (Γ.g.kind v).gPower = 1 → ∃ K, Γ.g.kind v = iKind K := by
    intro v h
    rcases hk v with h' | ⟨b, h'⟩ | h'
    · rw [h'] at h; cases h
    · rw [h'] at h; cases h
    · exact h'
  obtain ⟨Kx, kx⟩ := hKK x ((hSx x).2 (.inl rfl))
  obtain ⟨Ky, ky⟩ := hKK y ((hSx y).2 (.inr rfl))
  -- the frame for an ordered pair of order-one vertices
  have main : ∀ (x y : Fin Γ.g.nV) (Kx Ky : Option (Fin nf)), x ≠ y → Γ.g.kind x = iKind Kx →
      Γ.g.kind y = iKind Ky → (∀ v, (Γ.g.kind v).gPower = 1 → v = x ∨ v = y) →
      ∃ V N, Frame Γ f anti V N Kx Ky (Γ.side x) (Γ.side y) := by
    intro x y Kx Ky hxy kx ky hS
    obtain ⟨yp, ep, p1, p2, p3, p4, p5⟩ := pdf_op_legs hP kp
    obtain ⟨yq, eq, q1, q2, q3, q4, q5⟩ := pdf_op_legs hP kq
    obtain ⟨x1, x2, x3, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := exists_legs hP.wf anti kx
    obtain ⟨y1, y2, y3, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := exists_legs hP.wf anti ky
    rw [sp, if_pos rfl] at p3
    rw [sq, if_neg (by simp)] at q3
    have np : yp ≠ ep := by rintro rfl; rw [p3] at p4; cases anti <;> cases p4
    have nq : yq ≠ eq := by rintro rfl; rw [q3] at q4; cases anti <;> cases q4
    have ko : ∀ (K : Option (Fin nf)) b, iKind K ≠ .pdfOp b ∧ iKind K ≠ .target := by
      intro K b; cases K <;> simp [iKind]
    have n1 : u ≠ p := by rintro rfl; rw [ku] at kp; cases kp
    have n2 : u ≠ q := by rintro rfl; rw [ku] at kq; cases kq
    have n3 : u ≠ x := by rintro rfl; rw [ku] at kx; exact (ko _ .gluon).2 kx.symm
    have n4 : u ≠ y := by rintro rfl; rw [ku] at ky; exact (ko _ .gluon).2 ky.symm
    have n5 : p ≠ x := by rintro rfl; rw [kp] at kx; exact (ko _ _).1 kx.symm
    have n6 : p ≠ y := by rintro rfl; rw [kp] at ky; exact (ko _ _).1 ky.symm
    have n7 : q ≠ x := by rintro rfl; rw [kq] at kx; exact (ko _ _).1 kx.symm
    have n8 : q ≠ y := by rintro rfl; rw [kq] at ky; exact (ko _ _).1 ky.symm
    let V : Fin 5 → Fin Γ.g.nV := ![u, p, q, x, y]
    let N : Fin 10 → Fin Γ.g.nH := ![yp, ep, yq, eq, x1, x2, x3, y1, y2, y3]
    have hVi : Function.Injective V := by
      intro i j h
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd h (by assumption)
        | exact absurd h.symm (by assumption)
    have hVc : ∀ v, v = u ∨ v = p ∨ v = q ∨ v = x ∨ v = y := by
      intro v
      rcases hk v with h | ⟨b, h⟩ | ⟨K, h⟩
      · exact .inl ((hut v).1 h)
      · rcases hops v b h with h | h
        exacts [.inr (.inl h), .inr (.inr (.inl h))]
      · rcases hS v (hi v K h) with h | h
        exacts [.inr (.inr (.inr (.inl h))), .inr (.inr (.inr (.inr h)))]
    have hvt : ∀ i, Γ.g.vtx (N i) = V (nvtx i) := by
      intro i; fin_cases i <;> assumption
    refine ⟨V, N, ⟨hVi, fun v => ?_⟩, fun i => ?_, fun i => ?_, fun i j h => ?_, hvt, fun h hh => ?_, fun i => ?_⟩
    · rcases hVc v with rfl | rfl | rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]
    · fin_cases i <;> assumption
    · fin_cases i
      exacts [hP.target_side u ku, sp, sq, rfl, rfl]
    · have hv : nvtx i = nvtx j := hVi (by rw [← hvt i, ← hvt j, h])
      fin_cases i <;> fin_cases j <;> first
        | rfl
        | exact absurd hv (by decide)
        | exact absurd h (by assumption)
        | exact absurd h.symm (by assumption)
    · rcases hVc (Γ.g.vtx h) with h' | h' | h' | h' | h'
      · rw [h', ku] at hh; exact absurd rfl hh
      · rcases p5 h h' with rfl | rfl
        exacts [⟨0, rfl⟩, ⟨1, rfl⟩]
      · rcases q5 h h' with rfl | rfl
        exacts [⟨2, rfl⟩, ⟨3, rfl⟩]
      · rcases a7 h h' with rfl | rfl | rfl
        exacts [⟨4, rfl⟩, ⟨5, rfl⟩, ⟨6, rfl⟩]
      · rcases b7 h h' with rfl | rfl | rfl
        exacts [⟨7, rfl⟩, ⟨8, rfl⟩, ⟨9, rfl⟩]
    · fin_cases i
      · exact p3.trans (by cases anti <;> rfl)
      · exact p4
      · exact q3.trans (by cases anti <;> rfl)
      · exact q4
      · exact a4
      · exact a5
      · exact a6
      · exact b4
      · exact b5
      · exact b6
  by_cases ho : Ky.isNone = true → Kx.isNone = true
  · obtain ⟨V, N, F⟩ := main x y Kx Ky hxy kx ky fun v h => (hSx v).1 h
    exact ⟨V, N, _, _, _, _, F, ho⟩
  · obtain ⟨V, N, F⟩ := main y x Ky Kx hxy.symm ky kx fun v h => ((hSx v).1 h).symm
    refine ⟨V, N, _, _, _, _, F, fun _ => ?_⟩
    by_contra hn
    exact ho fun h => absurd h hn

/-! ### The classification -/

/-- **[P4.h10.c.d39]** Kinds of the order-one vertices of [P4.h10.c.d17]. -/
def Std.K (f : Fin nf) : Std → Option (Fin nf) × Option (Fin nf)
  | .lad => (some f, some f)
  | .mix _ => (none, some f)
  | .wil _ => (none, none)

/-- **[P4.h10.c.1] Classification:** a quark or antiquark PDF graph of order two for which the quark chain [GE.E32]
exists has one of the five patterns [P4.h10.c.d17]; two emissions from the Wilson line are ordered left, right. -/
theorem exists_std {f : Fin nf} {anti : Bool} (hP : Γ.IsPDF (ladderParton f anti)) (h2 : Γ.g.gPower = 2)
    {t : Term Γ} (hc : pdfChain t ≠ none) :
    ∃ (S : Std) (V : Fin 5 → Fin Γ.g.nV) (N : Fin 10 → Fin Γ.g.nH) (s0 s1 : Bool),
      Frame Γ f anti V N (S.K f).1 (S.K f).2 s0 s1 ∧ HasPat Γ V N S.pat ∧
        (S.eik = (true, true) → ¬ (s0 = false ∧ s1 = true)) := by
  obtain ⟨h0, g0, ht, ⟨g, hg⟩, -, hall⟩ := pdfChain_spec hc
  obtain ⟨V, N, K0, K1, s0, s1, F, ho⟩ := exists_frame hP h2 fun v => by
    rcases hall v with h | h | h | ⟨⟨g, h⟩, -⟩
    exacts [.inl h, .inr (.inl h), .inr (.inr ⟨none, h⟩), .inr (.inr ⟨some g, h⟩)]
  obtain ⟨P, H⟩ := F.exists_pat
  obtain ⟨c, a, b, h1, h3, h4, S, -, hS, hs, hQ⟩ := concl_of_pat ho (F.partner_ok H hP) (F.symm H)
    (F.cLeg H hP.wf ht hg) (F.cLoop H hP.wf hc) (F.cCorr H hP.no_target_leg) s0 s1 (F.cPath H hP) (F.cReach H hP)
  have F' := F.reindex c a b h1 h3 h4
  have H' := H.reindex c a b hQ
  have hkk : ((bif c then K1 else K0).isNone, (bif c then K0 else K1).isNone) = S.eik := by
    rw [hS]; cases c
    · rfl
    · have := h1 rfl
      simp only [cond_true]; rw [this]
  refine ⟨S, _, _, _, _, ?_, H', hs⟩
  generalize V ∘ vexch c = V' at F' H'
  generalize N ∘ rho c a b = N' at F' H'
  generalize (bif c then K1 else K0) = L0 at F' hkk
  generalize (bif c then K0 else K1) = L1 at F' hkk
  have hdual : ∀ i j, S.pat i = some j → nfield f anti L0 L1 j = (nfield f anti L0 L1 i).dual := by
    intro i j h
    rw [← F'.field, ← F'.field, ← H'.some i j h, hP.wf.dual]
  have hq : ∀ g g' : Fin nf, qf anti g = qf anti g' → g = g' := by
    intro g g' h; cases anti <;> simpa [qf] using h
  have hdd : ∀ φ : FieldKind nf, φ.dual.dual = φ := by intro φ; cases φ <;> rfl
  rcases S with _ | m | J
  · cases L0 with
    | none => simp [Std.eik] at hkk
    | some g0 =>
      cases L1 with
      | none => simp [Std.eik] at hkk
      | some g1 =>
        have e0 : g0 = f := hq _ _ (by simpa [nfield, leg1, hdd] using hdual 0 4 rfl)
        have e1 : g1 = f := hq _ _ (by
          have := congrArg FieldKind.dual (hdual 2 8 rfl)
          simpa [nfield, leg2, hdd] using this)
        subst e0 e1; exact F'
  · cases L0 with
    | some g0 => simp [Std.eik] at hkk
    | none =>
      cases L1 with
      | none => simp [Std.eik] at hkk
      | some g1 =>
        have e1 : g1 = f := by
          cases m
          · refine hq _ _ ?_
            have := congrArg FieldKind.dual (hdual 2 8 rfl)
            simpa [nfield, leg2, hdd] using this
          · exact hq _ _ (by simpa [nfield, leg1, hdd] using hdual 0 7 rfl)
        subst e1; exact F'
  · cases L0 with
    | some g0 => simp [Std.eik] at hkk
    | none =>
      cases L1 with
      | some g1 => simp [Std.eik] at hkk
      | none => exact F'

/-! ### Matching -/

section Match

variable {f : Fin nf} {anti : Bool} {K0 K1 : Option (Fin nf)} {s0 s1 : Bool} {P : Pat}

/-- **[P4.h10.c.d40]** All half-edges from a frame and a pattern: the numbered ones and the legs of the target. -/
def ends (Γ : CutGraph nf) (N : Fin 10 → Fin Γ.g.nH) (P : Pat) : Fin 10 ⊕ {i // P i = none} → Fin Γ.g.nH :=
  Sum.elim N fun i => Γ.g.pair (N i)

/-- **[P4.h10.c.m1]** The map [P4.h10.c.d40] is a bijection. -/
theorem ends_bijective {V : Fin 5 → Fin Γ.g.nV} {N : Fin 10 → Fin Γ.g.nH} (hwf : Γ.g.WellFormed)
    (F : Frame Γ f anti V N K0 K1 s0 s1) (H : HasPat Γ V N P) : Function.Bijective (ends Γ N P) := by
  have hne : ∀ i (j : {i // P i = none}), N i ≠ Γ.g.pair (N j) := by
    intro i j h
    have := H.none j j.2
    rw [← h, F.vtx] at this
    exact nvtx_ne_zero i (F.bij.1 this)
  constructor
  · rintro (i | i) (j | j) h
    · exact congrArg _ (F.inj h)
    · exact absurd h (hne i j)
    · exact absurd h.symm (hne j i)
    · have : N i = N j := by rw [← Γ.g.pair_invol (N i), show Γ.g.pair (N i) = Γ.g.pair (N j) from h, Γ.g.pair_invol]
      exact congrArg _ (Subtype.ext (F.inj this))
  · intro h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · obtain ⟨i, hi⟩ := F.cover _ (hwf.no_target_selfloop h ht)
      have hh : h = Γ.g.pair (N i) := by rw [← hi, Γ.g.pair_invol]
      refine ⟨.inr ⟨i, ?_⟩, hh.symm⟩
      cases hp : P i with
      | none => rfl
      | some j => rw [hh, H.some i j hp] at ht; exact absurd ht (F.not_target j)
    · obtain ⟨i, hi⟩ := F.cover h ht
      exact ⟨.inl i, hi.symm⟩

/-- **[P4.h10.c.m2] Matching:** two graphs with the same kinds, sides and pattern are relabellings of each other. -/
theorem mem_labellings_of_frame {Γ₀ : CutGraph nf} (h0 : Γ₀.g.WellFormed) (h1 : Γ.g.WellFormed)
    {V₀ : Fin 5 → Fin Γ₀.g.nV} {N₀ : Fin 10 → Fin Γ₀.g.nH} {V : Fin 5 → Fin Γ.g.nV} {N : Fin 10 → Fin Γ.g.nH}
    (F₀ : Frame Γ₀ f anti V₀ N₀ K0 K1 s0 s1) (H₀ : HasPat Γ₀ V₀ N₀ P) (F : Frame Γ f anti V N K0 K1 s0 s1)
    (H : HasPat Γ V N P) : Γ ∈ CtGraphs.labellings Γ₀ := by
  let eV := Equiv.ofBijective V₀ F₀.bij
  let eH := Equiv.ofBijective _ (ends_bijective h0 F₀ H₀)
  have hV : ∀ i, eV.symm (V₀ i) = i := eV.symm_apply_apply
  have hH : ∀ z, eH.symm (ends Γ₀ N₀ P z) = z := eH.symm_apply_apply
  have sV := F₀.bij.2
  have sH := (ends_bijective h0 F₀ H₀).2
  refine CtGraphs.mem_labellings_of_bijective (V ∘ eV.symm) (ends Γ N P ∘ eH.symm) (F.bij.comp eV.symm.bijective)
    ((ends_bijective h1 F H).comp eH.symm.bijective) ?_ ?_ ?_ ?_ ?_
  · intro h; obtain ⟨z, rfl⟩ := sH h
    rw [Function.comp_apply, hH, Function.comp_apply]
    rcases z with i | i
    · change Γ.g.vtx (N i) = V (eV.symm (Γ₀.g.vtx (N₀ i)))
      rw [F.vtx, F₀.vtx, hV]
    · change Γ.g.vtx (Γ.g.pair (N i)) = V (eV.symm (Γ₀.g.vtx (Γ₀.g.pair (N₀ i))))
      rw [H.none i i.2, H₀.none i i.2, hV]
  · intro v; obtain ⟨i, rfl⟩ := sV v
    rw [Function.comp_apply, hV, F.kind, F₀.kind]
  · intro h; obtain ⟨z, rfl⟩ := sH h
    rw [Function.comp_apply, hH, Function.comp_apply]
    rcases z with i | i
    · change Γ.g.pair (N i) = ends Γ N P (eH.symm (Γ₀.g.pair (N₀ i)))
      cases hp : P i with
      | none =>
        have : Γ₀.g.pair (N₀ i) = ends Γ₀ N₀ P (.inr ⟨i, hp⟩) := rfl
        rw [this, hH]; rfl
      | some j =>
        have : Γ₀.g.pair (N₀ i) = ends Γ₀ N₀ P (.inl j) := H₀.some i j hp
        rw [this, hH]; exact H.some i j hp
    · change Γ.g.pair (Γ.g.pair (N i)) = ends Γ N P (eH.symm (Γ₀.g.pair (Γ₀.g.pair (N₀ i))))
      have : Γ₀.g.pair (Γ₀.g.pair (N₀ i)) = ends Γ₀ N₀ P (.inl i) := Γ₀.g.pair_invol _
      rw [this, hH]; exact Γ.g.pair_invol _
  · intro h; obtain ⟨z, rfl⟩ := sH h
    rw [Function.comp_apply, hH]
    rcases z with i | i
    · change Γ.g.field (N i) = Γ₀.g.field (N₀ i)
      rw [F.field, F₀.field]
    · change Γ.g.field (Γ.g.pair (N i)) = Γ₀.g.field (Γ₀.g.pair (N₀ i))
      rw [h1.dual, h0.dual, F.field, F₀.field]
  · intro v; obtain ⟨i, rfl⟩ := sV v
    rw [Function.comp_apply, hV, F.side, F₀.side]

end Match

end PdfTwo

end DISFact
