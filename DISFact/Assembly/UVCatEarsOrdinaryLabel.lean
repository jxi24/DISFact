import DISFact.Assembly.UVCatEarsOrdinary
import DISFact.Assembly.UVClassifyLabel

/-!
# Labelling bijections for the ordinary two-flavor cat's ears (R.15a.3.E.h2j step 4)

B67, h2j step 4: a graph whose leg adjacencies match one of the 12 families of
`UVCatEarsOrdinary.lean` is one of its labellings. As `UVClassifyLabel.lean`, except that the
target carries four legs (possibly two of one field, `f = g` or the N2 gluons), so half-edges are
identified by vertex, field and the vertex at the other end ([R.15a.3.E.h2j19],
[R.15a.3.E.h2j20]). The per-family lemmas are generated text.
-/

namespace DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.E.h2j19] Labellings from leg adjacency, legs identified by both ends** (B67, h2j
step 4): as [R.15a.3.p3.h7b], with half-edges determined by vertex, field and the vertex at the
other end of their line. -/
theorem mem_labellings_of_legAdj3 {Γ₀ Γ : CutGraph nf}
    (V : Fin Γ₀.g.nV → Fin Γ.g.nV) (hV : Function.Bijective V) (hnH : Γ.g.nH = Γ₀.g.nH)
    (huniq : ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y →
      Γ.g.vtx (Γ.g.pair x) = Γ.g.vtx (Γ.g.pair y) → x = y)
    (huniq₀ : ∀ x y, Γ₀.g.vtx x = Γ₀.g.vtx y → Γ₀.g.field x = Γ₀.g.field y →
      Γ₀.g.vtx (Γ₀.g.pair x) = Γ₀.g.vtx (Γ₀.g.pair y) → x = y)
    (hdual : ∀ h, Γ.g.field (Γ.g.pair h) = (Γ.g.field h).dual)
    (hdual₀ : ∀ h, Γ₀.g.field (Γ₀.g.pair h) = (Γ₀.g.field h).dual)
    (hadj : ∀ h, LegAdj Γ (V (Γ₀.g.vtx h)) (Γ₀.g.field h) (V (Γ₀.g.vtx (Γ₀.g.pair h))))
    (hkind : ∀ v, Γ.g.kind (V v) = Γ₀.g.kind v)
    (hside : ∀ v, Γ.side (V v) = Γ₀.side v) :
    Γ ∈ labellings Γ₀ := by
  classical
  choose H hHv hHf hHp using hadj
  have hinj : Function.Injective H := by
    intro i j hij
    refine huniq₀ i j (hV.1 ?_) ?_ (hV.1 ?_)
    · rw [← hHv i, ← hHv j, hij]
    · rw [← hHf i, ← hHf j, hij]
    · rw [← hHp i, ← hHp j, hij]
  have hH : Function.Bijective H :=
    (Fintype.bijective_iff_injective_and_card H).mpr ⟨hinj, by simp [hnH]⟩
  refine mem_labellings_of_bijective V H hV hH hHv hkind (fun h => ?_) hHf hside
  refine huniq _ _ ?_ ?_ ?_
  · rw [hHp, hHv]
  · rw [hdual, hHf, hHf, hdual₀]
  · rw [Γ.g.pair_invol, hHv, hHp, Γ₀.g.pair_invol]

/-- **[R.15a.3.E.h2j20] Legs are determined by both ends** (B67, h2j step 4): if every vertex
other than the target `u` is a current or a `qqg` vertex and no line joins `u` to itself, two
half-edges with the same vertex, field and far-end vertex coincide ([R.15a.3.p3.h7c] at the
near end, or at the far end for target legs). -/
theorem legUniq_of_target {Γ : CutGraph nf} (hD : Γ.IsDIS) {u : Fin Γ.g.nV}
    (hnt : ∀ v, v ≠ u → (∃ g, Γ.g.kind v = .current g) ∨ ∃ g, Γ.g.kind v = .qqg g)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u) :
    ∀ x y, Γ.g.vtx x = Γ.g.vtx y → Γ.g.field x = Γ.g.field y →
      Γ.g.vtx (Γ.g.pair x) = Γ.g.vtx (Γ.g.pair y) → x = y := by
  intro x y hv hf hp
  by_cases hxu : Γ.g.vtx x = u
  · have h := vtxField_inj hD (hnt _ (hTT x hxu)) rfl hp.symm
      (by rw [hD.wf.dual, hD.wf.dual, hf])
    simpa [Γ.g.pair_invol] using congrArg Γ.g.pair h
  · exact vtxField_inj hD (hnt _ hxu) rfl hv.symm hf

/-- **[R.15a.3.E.h2j21a] `catEarsVertexLeftFG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsVertexLeftFG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsVertexLeftFG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsVertexLeftFG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark f) w₁)
    (A2 : LegAdj Γ u (.antiquark f) w₂)
    (A3 : LegAdj Γ u (.quark g) q)
    (A4 : LegAdj Γ u (.antiquark g) q)
    (A5 : LegAdj Γ p (.quark f) w₂)
    (A6 : LegAdj Γ p (.antiquark f) w₁)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current f)
    (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true)
    (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21b] `catEarsTriangleLeftFG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsTriangleLeftFG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsTriangleLeftFG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsTriangleLeftFG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.gluon) w₁)
    (A2 : LegAdj Γ u (.gluon) w₂)
    (A3 : LegAdj Γ u (.quark g) q)
    (A4 : LegAdj Γ u (.antiquark g) q)
    (A5 : LegAdj Γ p (.quark f) w₁)
    (A6 : LegAdj Γ p (.antiquark f) w₂)
    (A7 : LegAdj Γ w₁ (.quark f) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current f)
    (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true)
    (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21c] `catEarsSelfEnergyLeftFG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyLeftFG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyLeftFG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyLeftFG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark f) w₁)
    (A2 : LegAdj Γ u (.antiquark f) p)
    (A3 : LegAdj Γ u (.quark g) q)
    (A4 : LegAdj Γ u (.antiquark g) q)
    (A5 : LegAdj Γ p (.antiquark f) w₂)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current f)
    (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true)
    (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21d] `catEarsSelfEnergyLeftCut` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyLeftCut f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyLeftCut_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyLeftCut f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark f) w₁)
    (A2 : LegAdj Γ u (.antiquark f) p)
    (A3 : LegAdj Γ u (.quark g) q)
    (A4 : LegAdj Γ u (.antiquark g) q)
    (A5 : LegAdj Γ p (.antiquark f) w₂)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current f)
    (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false)
    (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21e] `catEarsSelfEnergyLeft'FG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyLeft'FG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyLeft'FG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyLeft'FG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ u (.antiquark f) w₂)
    (A3 : LegAdj Γ u (.quark g) q)
    (A4 : LegAdj Γ u (.antiquark g) q)
    (A5 : LegAdj Γ p (.quark f) w₁)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current f)
    (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true)
    (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21f] `catEarsSelfEnergyLeft'Cut` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyLeft'Cut f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyLeft'Cut_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyLeft'Cut f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark f) p)
    (A2 : LegAdj Γ u (.antiquark f) w₂)
    (A3 : LegAdj Γ u (.quark g) q)
    (A4 : LegAdj Γ u (.antiquark g) q)
    (A5 : LegAdj Γ p (.quark f) w₁)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current f)
    (kq : Γ.g.kind q = .current g)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false)
    (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21g] `catEarsVertexRightFG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsVertexRightFG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsVertexRightFG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsVertexRightFG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark g) p)
    (A2 : LegAdj Γ u (.antiquark g) p)
    (A3 : LegAdj Γ u (.quark f) w₁)
    (A4 : LegAdj Γ u (.antiquark f) w₂)
    (A5 : LegAdj Γ q (.quark f) w₂)
    (A6 : LegAdj Γ q (.antiquark f) w₁)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current g)
    (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false)
    (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21h] `catEarsTriangleRightFG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsTriangleRightFG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsTriangleRightFG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsTriangleRightFG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark g) p)
    (A2 : LegAdj Γ u (.antiquark g) p)
    (A3 : LegAdj Γ u (.gluon) w₁)
    (A4 : LegAdj Γ u (.gluon) w₂)
    (A5 : LegAdj Γ q (.quark f) w₁)
    (A6 : LegAdj Γ q (.antiquark f) w₂)
    (A7 : LegAdj Γ w₁ (.quark f) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current g)
    (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false)
    (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21i] `catEarsSelfEnergyRightFG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyRightFG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyRightFG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyRightFG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark g) p)
    (A2 : LegAdj Γ u (.antiquark g) p)
    (A3 : LegAdj Γ u (.quark f) w₁)
    (A4 : LegAdj Γ u (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) w₂)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current g)
    (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false)
    (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21j] `catEarsSelfEnergyRightCut` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyRightCut f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyRightCut_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyRightCut f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark g) p)
    (A2 : LegAdj Γ u (.antiquark g) p)
    (A3 : LegAdj Γ u (.quark f) w₁)
    (A4 : LegAdj Γ u (.antiquark f) q)
    (A5 : LegAdj Γ q (.antiquark f) w₂)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current g)
    (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true)
    (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21k] `catEarsSelfEnergyRight'FG` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyRight'FG f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyRight'FG_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyRight'FG f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark g) p)
    (A2 : LegAdj Γ u (.antiquark g) p)
    (A3 : LegAdj Γ u (.quark f) q)
    (A4 : LegAdj Γ u (.antiquark f) w₂)
    (A5 : LegAdj Γ q (.quark f) w₁)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current g)
    (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = false)
    (s₂ : Γ.side w₂ = false) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

/-- **[R.15a.3.E.h2j21l] `catEarsSelfEnergyRight'Cut` from its leg adjacencies**
(B67, h2j step 4; as [R.15a.3.p3.h7r0], skeleton generalized to `Γ₀` by `hG`): the vertices
`![u, p, q, w₁, w₂]` are the vertices `0`–`4` of `catEarsSelfEnergyRight'Cut f g`,
and each of its seven lines is a leg adjacency in `Γ`. -/
theorem mem_catEarsSelfEnergyRight'Cut_of_adj' {Γ Γ₀ : CutGraph nf} (hD : Γ.IsDIS) (f g : Fin nf)
    (hG : catEarsSelfEnergyRight'Cut f g = Γ₀) {u p q w₁ w₂ : Fin Γ.g.nV}
    (hV : Function.Bijective (![u, p, q, w₁, w₂] : Fin 5 → Fin Γ.g.nV)) (hnH : Γ.g.nH = 14)
    (hTT : ∀ x, Γ.g.vtx x = u → Γ.g.vtx (Γ.g.pair x) ≠ u)
    (A1 : LegAdj Γ u (.quark g) p)
    (A2 : LegAdj Γ u (.antiquark g) p)
    (A3 : LegAdj Γ u (.quark f) q)
    (A4 : LegAdj Γ u (.antiquark f) w₂)
    (A5 : LegAdj Γ q (.quark f) w₁)
    (A6 : LegAdj Γ w₁ (.quark f) w₂)
    (A7 : LegAdj Γ w₁ (.gluon) w₂)
    (ku : Γ.g.kind u = .target)
    (kp : Γ.g.kind p = .current g)
    (kq : Γ.g.kind q = .current f)
    (k₁ : Γ.g.kind w₁ = .qqg f)
    (k₂ : Γ.g.kind w₂ = .qqg f)
    (su : Γ.side u = true)
    (sp : Γ.side p = true)
    (sq : Γ.side q = false)
    (s₁ : Γ.side w₁ = true)
    (s₂ : Γ.side w₂ = true) :
    Γ ∈ labellings Γ₀ := by
  have h5 : Γ₀.g.nV = 5 := by subst hG; rfl
  have h14 : Γ.g.nH = Γ₀.g.nH := by subst hG; exact hnH
  refine mem_labellings_of_legAdj3 (fun i => ![u, p, q, w₁, w₂] (i.cast h5))
    (hV.comp ⟨Fin.cast_injective h5, fun j => ⟨j.cast h5.symm, by simp⟩⟩) h14
    (legUniq_of_target hD (u := u) (fun v hv => ?_) hTT) ?_ hD.wf.dual ?_ ?_ ?_ ?_
  · obtain ⟨i, rfl⟩ := hV.2 v
    fin_cases i
    · exact absurd rfl hv
    · simp [kp]
    · simp [kq]
    · simp [k₁]
    · simp [k₂]
  all_goals subst hG
  · intro x y hv hf hp
    fin_cases x <;> fin_cases y <;> first | rfl | simp at hv hf hp
  · intro h; fin_cases h <;> simp [FieldKind.dual]
  · intro h
    fin_cases h <;> simp <;>
      first
      | exact A1
      | exact A2
      | exact A3
      | exact A4
      | exact A5
      | exact A6
      | exact A7
      | exact A1.symm hD.wf.dual
      | exact A2.symm hD.wf.dual
      | exact A3.symm hD.wf.dual
      | exact A4.symm hD.wf.dual
      | exact A5.symm hD.wf.dual
      | exact A6.symm hD.wf.dual
      | exact A7.symm hD.wf.dual
  · intro v; fin_cases v <;> simp [ku, kp, kq, k₁, k₂]
  · intro v; fin_cases v <;> simp [su, sp, sq, s₁, s₂]

end DISFact.CtGraphs
