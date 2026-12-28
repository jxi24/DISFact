import DISFact.Assembly.PdfTwoClassify
import DISFact.Assembly.PdfTwoEmission
import DISFact.Assembly.PdfChainGluonMem
import DISFact.Assembly.PartnerIdentity
import DISFact.Assembly.OrderTwoLadderTop
import DISFact.Assembly.OrderOneClassify

/-!
# [P4.h10.c] The representatives of the order-two PDF classes

The eight classes that carry the order-two quark or antiquark PDF: the ladder [P4.h11.d2], the graphs with one gluon
between the quark line and the Wilson line, and the graphs with two target gluons on the Wilson line.
-/

namespace DISFact

namespace PdfTwo

open CutGraph DISFact.GE OrderTwo

variable {nf : ℕ}

/-- **[P4.h10.c.d41] Shapes of the live order-two PDF graphs:** `ladder`; `mixed m s`: a `qqg` vertex on the leg of
the operator on side `m`, on that side of the cut, joined by a gluon to an `eikonalG` vertex on side `s` (`m = s`:
virtual, otherwise real); `wilson c`: two target gluons on the Wilson line, both on side `b` for `c = some b`, one on
each side for `c = none`. -/
inductive PdfTwoShape
  | ladder
  | mixed (m s : Bool)
  | wilson (c : Option Bool)
  deriving DecidableEq, Fintype

/-- **[P4.h10.c.d42]** The graphs `mixed m s` [P4.h10.c.d41]: `3` is the `eikonalG` vertex, `4` the `qqg` vertex. The
numbering is that of [GE.E32m] (`m` left) and of its mirror [P4.h13.reg.c.x.d1] (`m` right). -/
abbrev mixG (f : Fin nf) (anti m s : Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 12
      vtx := ![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .eikonalG, .qqg f]
      pair := if m then ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] else ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8]
      pair_invol := by cases m <;> decide
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .antiquark f, .eikonal, .quark f, .eikonal,
          .eikonal, .eikonal, .gluon, .antiquark f, .quark f, .gluon] : Fin 12 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, s, m]

/-- **[P4.h10.c.d43]** The graphs `wilson c` [P4.h10.c.d41], numbered as [GE.E32g]. -/
abbrev wilG (f : Fin nf) (anti : Bool) (c : Option Bool) : CutGraph nf where
  g :=
    { nV := 5
      nH := 14
      vtx := ![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4]
      kind := ![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .eikonalG, .eikonalG]
      pair := if c.isSome then ![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3]
        else ![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3]
      pair_invol := by decide +revert
      field := fun h =>
        let x : FieldKind nf := (![.quark f, .antiquark f, .gluon, .gluon, .antiquark f, .eikonal, .quark f,
          .eikonal, .eikonal, .eikonal, .gluon, .eikonal, .eikonal, .gluon] : Fin 14 → FieldKind nf) h
        if anti then x.dual else x }
  side := ![true, true, false, c.getD true, c.getD false]

/-- **[P4.h10.c.d44]** The representative of a shape. -/
def PdfTwoShape.graph (f : Fin nf) (anti : Bool) : PdfTwoShape → CutGraph nf
  | .ladder => pdfLadder f anti
  | .mixed m s => mixG f anti m s
  | .wilson c => wilG f anti c

/-- **[P4.h10.c.r1] The named graphs** among the representatives: the ladder [P4.h11.d2], the graphs with a gluon
between quark and Wilson line [GE.E32m], [P4.h13.reg.c.x.d1], and the graphs with two target gluons [GE.E32g]. -/
theorem PdfTwoShape.graph_named (f : Fin nf) (anti : Bool) :
    PdfTwoShape.ladder.graph f anti = pdfLadder f anti ∧
      (PdfTwoShape.mixed true false).graph f false = chainWilsonGraph f true ∧
      (PdfTwoShape.mixed false true).graph f false = chainWilsonMirror f ∧
      (PdfTwoShape.mixed true true).graph f false = chainWilsonGraph f false ∧
      (PdfTwoShape.wilson (some true)).graph f false = twoEmissionLeft f ∧
      (PdfTwoShape.wilson none).graph f false = twoEmissionBoth f :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### Wilson-line paths -/

section Paths

variable {Γ : CutGraph nf} {a : Parton nf}

/-- **[P4.h10.c.r2]** One outward step, from the sides. -/
theorem step_of_side {h h' k : Fin Γ.g.nH} (fh : Γ.g.field h = .eikonal) (fk : Γ.g.field k = .eikonal)
    (hp : Γ.g.pair h = h') (hk : Γ.g.kind (Γ.g.vtx h') = .eikonalG) (hv : Γ.g.vtx k = Γ.g.vtx h') (hne : k ≠ h')
    (hs : Γ.side (Γ.g.vtx h) = Γ.side (Γ.g.vtx h')) : Γ.WilsonStep h k :=
  ⟨fh, fun hc => hc.2.2 (by rw [hp]; exact hs), by rw [hp]; exact hk, by rw [hp]; exact hv, by rw [hp]; exact hne, fk⟩

/-- **[P4.h10.c.r3]** A cut Wilson line, from the sides. -/
theorem cut_of_side {h h' : Fin Γ.g.nH} (fh : Γ.g.field h = .eikonal) (hp : Γ.g.pair h = h')
    (h1 : Γ.g.kind (Γ.g.vtx h) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx h') ≠ .target)
    (hs : Γ.side (Γ.g.vtx h) ≠ Γ.side (Γ.g.vtx h')) : Γ.IsCutEikonal h :=
  ⟨⟨h1, by rw [hp]; exact h2, by rw [hp]; exact hs⟩, fh⟩

/-- **[P4.h10.c.r4]** Wilson paths of a line `e₀ – e₁ e₂ – e₃` with one emission. -/
theorem paths_one {e0 e1 e2 e3 : Fin Γ.g.nH} (k0 : Γ.g.kind (Γ.g.vtx e0) = .pdfOp a)
    (k3 : Γ.g.kind (Γ.g.vtx e3) = .pdfOp a) (k1 : Γ.g.kind (Γ.g.vtx e1) = .eikonalG) (v2 : Γ.g.vtx e2 = Γ.g.vtx e1)
    (hne : e1 ≠ e2) (f0 : Γ.g.field e0 = .eikonal) (f1 : Γ.g.field e1 = .eikonal) (f2 : Γ.g.field e2 = .eikonal)
    (f3 : Γ.g.field e3 = .eikonal) (p0 : Γ.g.pair e0 = e1) (p2 : Γ.g.pair e2 = e3)
    (s0 : Γ.side (Γ.g.vtx e0) = true) (s3 : Γ.side (Γ.g.vtx e3) = false) :
    ∀ h, h = e0 ∨ h = e1 ∨ h = e2 ∨ h = e3 → Γ.OnWilsonPath a h := by
  have p1 : Γ.g.pair e1 = e0 := by rw [← p0, Γ.g.pair_invol]
  have p3 : Γ.g.pair e3 = e2 := by rw [← p2, Γ.g.pair_invol]
  have k2 : Γ.g.kind (Γ.g.vtx e2) = .eikonalG := by rw [v2]; exact k1
  cases hs : Γ.side (Γ.g.vtx e1)
  · have st := step_of_side f3 f1 p3 k2 v2.symm hne (by rw [s3, v2, hs])
    have ct := cut_of_side f1 p1 (by rw [k1]; simp) (by rw [k0]; simp) (by rw [hs, s0]; simp)
    rintro h (rfl | rfl | rfl | rfl)
    · exact ⟨e3, e1, e1, k3, f3, .single st, .inr p0.symm, .refl, ct⟩
    · exact ⟨e3, _, _, k3, f3, .single st, .inl rfl, .refl, ct⟩
    · exact ⟨e3, e3, e1, k3, f3, .refl, .inr p2.symm, .single st, ct⟩
    · exact ⟨_, _, e1, k3, f3, .refl, .inl rfl, .single st, ct⟩
  · have st := step_of_side f0 f2 p0 k1 v2 hne.symm (by rw [s0, hs])
    have ct := cut_of_side f2 p2 (by rw [k2]; simp) (by rw [k3]; simp) (by rw [v2, hs, s3]; simp)
    rintro h (rfl | rfl | rfl | rfl)
    · exact ⟨_, _, e2, k0, f0, .refl, .inl rfl, .single st, ct⟩
    · exact ⟨e0, e0, e2, k0, f0, .refl, .inr p1.symm, .single st, ct⟩
    · exact ⟨e0, _, _, k0, f0, .single st, .inl rfl, .refl, ct⟩
    · exact ⟨e0, e2, e2, k0, f0, .single st, .inr p3.symm, .refl, ct⟩

/-- **[P4.h10.c.r5]** Wilson paths of a line `e₀ – e₁ e₂ – e₃ e₄ – e₅` with two emissions, sides ordered. -/
theorem paths_two {e0 e1 e2 e3 e4 e5 : Fin Γ.g.nH} (k0 : Γ.g.kind (Γ.g.vtx e0) = .pdfOp a)
    (k5 : Γ.g.kind (Γ.g.vtx e5) = .pdfOp a) (k1 : Γ.g.kind (Γ.g.vtx e1) = .eikonalG)
    (k3 : Γ.g.kind (Γ.g.vtx e3) = .eikonalG) (v2 : Γ.g.vtx e2 = Γ.g.vtx e1) (v4 : Γ.g.vtx e4 = Γ.g.vtx e3)
    (n1 : e1 ≠ e2) (n3 : e3 ≠ e4) (f0 : Γ.g.field e0 = .eikonal) (f1 : Γ.g.field e1 = .eikonal)
    (f2 : Γ.g.field e2 = .eikonal) (f3 : Γ.g.field e3 = .eikonal) (f4 : Γ.g.field e4 = .eikonal)
    (f5 : Γ.g.field e5 = .eikonal) (p0 : Γ.g.pair e0 = e1) (p2 : Γ.g.pair e2 = e3) (p4 : Γ.g.pair e4 = e5)
    (s0 : Γ.side (Γ.g.vtx e0) = true) (s5 : Γ.side (Γ.g.vtx e5) = false)
    (hs : Γ.side (Γ.g.vtx e3) = true → Γ.side (Γ.g.vtx e1) = true) :
    ∀ h, h = e0 ∨ h = e1 ∨ h = e2 ∨ h = e3 ∨ h = e4 ∨ h = e5 → Γ.OnWilsonPath a h := by
  have p1 : Γ.g.pair e1 = e0 := by rw [← p0, Γ.g.pair_invol]
  have p3 : Γ.g.pair e3 = e2 := by rw [← p2, Γ.g.pair_invol]
  have p5 : Γ.g.pair e5 = e4 := by rw [← p4, Γ.g.pair_invol]
  have k2 : Γ.g.kind (Γ.g.vtx e2) = .eikonalG := by rw [v2]; exact k1
  have k4 : Γ.g.kind (Γ.g.vtx e4) = .eikonalG := by rw [v4]; exact k3
  cases h3 : Γ.side (Γ.g.vtx e3)
  · have t5 := step_of_side f5 f3 p5 k4 v4.symm n3 (by rw [s5, v4, h3])
    cases h1 : Γ.side (Γ.g.vtx e1)
    · have t3 := step_of_side f3 f1 p3 k2 v2.symm n1 (by rw [h3, v2, h1])
      have ct := cut_of_side f1 p1 (by rw [k1]; simp) (by rw [k0]; simp) (by rw [h1, s0]; simp)
      have g0 : Γ.OnWilsonPath a e0 := ⟨e5, e1, e1, k5, f5, .tail (.single t5) t3, .inr p0.symm, .refl, ct⟩
      have g1 : Γ.OnWilsonPath a e1 := ⟨e5, e1, e1, k5, f5, .tail (.single t5) t3, .inl rfl, .refl, ct⟩
      have g2 : Γ.OnWilsonPath a e2 := ⟨e5, e3, e1, k5, f5, .single t5, .inr p2.symm, .single t3, ct⟩
      have g3 : Γ.OnWilsonPath a e3 := ⟨e5, e3, e1, k5, f5, .single t5, .inl rfl, .single t3, ct⟩
      have g4 : Γ.OnWilsonPath a e4 := ⟨e5, e5, e1, k5, f5, .refl, .inr p4.symm, .tail (.single t5) t3, ct⟩
      have g5 : Γ.OnWilsonPath a e5 := ⟨e5, e5, e1, k5, f5, .refl, .inl rfl, .tail (.single t5) t3, ct⟩
      rintro h (h | h | h | h | h | h) <;> rw [h] <;> assumption
    · have t0 := step_of_side f0 f2 p0 k1 v2 n1.symm (by rw [s0, h1])
      have c2 := cut_of_side f2 p2 (by rw [k2]; simp) (by rw [k3]; simp) (by rw [v2, h1, h3]; simp)
      have c3 := cut_of_side f3 p3 (by rw [k3]; simp) (by rw [k2]; simp) (by rw [v2, h1, h3]; simp)
      have g0 : Γ.OnWilsonPath a e0 := ⟨e0, e0, e2, k0, f0, .refl, .inl rfl, .single t0, c2⟩
      have g1 : Γ.OnWilsonPath a e1 := ⟨e0, e0, e2, k0, f0, .refl, .inr p1.symm, .single t0, c2⟩
      have g2 : Γ.OnWilsonPath a e2 := ⟨e0, e2, e2, k0, f0, .single t0, .inl rfl, .refl, c2⟩
      have g3 : Γ.OnWilsonPath a e3 := ⟨e0, e2, e2, k0, f0, .single t0, .inr p3.symm, .refl, c2⟩
      have g4 : Γ.OnWilsonPath a e4 := ⟨e5, e5, e3, k5, f5, .refl, .inr p4.symm, .single t5, c3⟩
      have g5 : Γ.OnWilsonPath a e5 := ⟨e5, e5, e3, k5, f5, .refl, .inl rfl, .single t5, c3⟩
      rintro h (h | h | h | h | h | h) <;> rw [h] <;> assumption
  · have h1 := hs h3
    have t0 := step_of_side f0 f2 p0 k1 v2 n1.symm (by rw [s0, h1])
    have t2 := step_of_side f2 f4 p2 k3 v4 n3.symm (by rw [v2, h1, h3])
    have ct := cut_of_side f4 p4 (by rw [k4]; simp) (by rw [k5]; simp) (by rw [v4, h3, s5]; simp)
    have g0 : Γ.OnWilsonPath a e0 := ⟨e0, e0, e4, k0, f0, .refl, .inl rfl, .tail (.single t0) t2, ct⟩
    have g1 : Γ.OnWilsonPath a e1 := ⟨e0, e0, e4, k0, f0, .refl, .inr p1.symm, .tail (.single t0) t2, ct⟩
    have g2 : Γ.OnWilsonPath a e2 := ⟨e0, e2, e4, k0, f0, .single t0, .inl rfl, .single t2, ct⟩
    have g3 : Γ.OnWilsonPath a e3 := ⟨e0, e2, e4, k0, f0, .single t0, .inr p3.symm, .single t2, ct⟩
    have g4 : Γ.OnWilsonPath a e4 := ⟨e0, e4, e4, k0, f0, .tail (.single t0) t2, .inl rfl, .refl, ct⟩
    have g5 : Γ.OnWilsonPath a e5 := ⟨e0, e4, e4, k0, f0, .tail (.single t0) t2, .inr p5.symm, .refl, ct⟩
    rintro h (h | h | h | h | h | h) <;> rw [h] <;> assumption

end Paths

/-! ### The representatives are PDF graphs -/

/-- **[P4.h10.c.r6]** Wilson paths of the graphs [P4.h10.c.d42]. -/
theorem mixG_paths (f : Fin nf) (anti m s : Bool) (h : Fin 12) (hh : (mixG f anti m s).g.field h = .eikonal) :
    (mixG f anti m s).OnWilsonPath (ladderParton f anti) h := by
  have he : h = 3 ∨ h = 6 ∨ h = 7 ∨ h = 5 := by
    cases anti <;> fin_cases h <;> simp_all [FieldKind.dual]
  refine paths_one (Γ := mixG f anti m s) (e0 := (3 : Fin 12)) (e1 := (6 : Fin 12)) (e2 := (7 : Fin 12))
    (e3 := (5 : Fin 12)) rfl rfl rfl rfl (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e))
    ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl h he
  · cases anti <;> rfl
  · cases anti <;> rfl
  · cases anti <;> rfl
  · cases anti <;> rfl
  · cases m <;> rfl
  · cases m <;> rfl

/-- **[P4.h10.c.r7]** Wilson paths of the graphs [P4.h10.c.d43]. -/
theorem wilG_paths (f : Fin nf) (anti : Bool) (c : Option Bool) (h : Fin 14)
    (hh : (wilG f anti c).g.field h = .eikonal) : (wilG f anti c).OnWilsonPath (ladderParton f anti) h := by
  have he : h = 5 ∨ h = 8 ∨ h = 9 ∨ h = 11 ∨ h = 12 ∨ h = 7 := by
    cases anti <;> fin_cases h <;> simp_all [FieldKind.dual]
  have hne {a b : Fin (wilG f anti c).g.nH} (hab : a.val ≠ b.val) : a ≠ b := fun e => hab (congrArg Fin.val e)
  rcases c with _ | b
  · refine paths_two (Γ := wilG f anti none) (e0 := (5 : Fin 14)) (e1 := (8 : Fin 14)) (e2 := (9 : Fin 14))
      (e3 := (12 : Fin 14)) (e4 := (11 : Fin 14)) (e5 := (7 : Fin 14)) rfl rfl rfl rfl rfl rfl
      (hne (Nat.ne_of_beq_eq_false rfl)) (hne (Nat.ne_of_beq_eq_false rfl))
      ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl (fun _ => rfl) h (by tauto)
    all_goals cases anti <;> rfl
  · refine paths_two (Γ := wilG f anti (some b)) (e0 := (5 : Fin 14)) (e1 := (8 : Fin 14)) (e2 := (9 : Fin 14))
      (e3 := (11 : Fin 14)) (e4 := (12 : Fin 14)) (e5 := (7 : Fin 14)) rfl rfl rfl rfl rfl rfl
      (hne (Nat.ne_of_beq_eq_false rfl)) (hne (Nat.ne_of_beq_eq_false rfl))
      ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl rfl (fun h => h) h he
    all_goals cases anti <;> rfl

/-- **[P4.h10.c.r8]** The graphs [P4.h10.c.d42] are PDF graphs of their operator. -/
theorem mixG_isPDF (f : Fin nf) (anti m s : Bool) : (mixG f anti m s).IsPDF (ladderParton f anti) where
  wf :=
    { no_external := by intro h; cases m <;> fin_cases h <;> simp
      dual := by intro h; cases anti <;> cases m <;> fin_cases h <;> rfl
      no_target_selfloop := by intro h; cases m <;> fin_cases h <;> simp
      signature := by
        intro v sig hsig
        cases anti
        · fin_cases v
          · cases hsig
          · exact .inr ⟨_, rfl, rfl⟩
          · cases hsig; exact .inl rfl
          · cases hsig; exact .inl rfl
          · cases hsig
            exact .inl (show ({.antiquark f, .quark f, .gluon} : Multiset (FieldKind nf)) = _ from
              Multiset.cons_swap _ _ _)
        · fin_cases v
          · cases hsig
          · exact .inr ⟨_, rfl, rfl⟩
          · cases hsig; exact .inl rfl
          · cases hsig; exact .inl rfl
          · cases hsig; exact .inl rfl
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        cases m
        · fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨9, rfl, rfl⟩
          · exact .tail (.single ⟨1, rfl, rfl⟩) ⟨11, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
        · fin_cases v
          · rfl
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨10, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .tail (.single ⟨0, rfl, rfl⟩) ⟨11, rfl, rfl⟩
          · exact .single ⟨0, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  ops := ⟨1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
    intro u b hu; fin_cases u <;> simp_all⟩
  no_current := by intro v; fin_cases v <;> rfl
  op_orient := by
    intro h hk he; cases anti <;> fin_cases h <;> simp_all [ladderParton, Parton.toField, FieldKind.dual]
  cut_ok := by intro h _; cases anti <;> fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  wilson_reach := by
    intro v t ht
    have h : t = 0 := by fin_cases t <;> simp_all
    subst t
    have hq : ∀ h : Fin 12, h ≠ 3 → h ≠ 5 → h ≠ 6 → h ≠ 7 → ¬ (mixG f anti m s).IsCutEikonal h := by
      intro h h1 h2 h3 h4 hc
      have := hc.2
      cases anti <;> fin_cases h <;> simp_all [FieldKind.dual]
    cases m
    · fin_cases v
      · rfl
      · exact .single ⟨2, rfl, rfl, hq 2 (by decide) (by decide) (by decide) (by decide)⟩
      · exact .tail (.single ⟨4, rfl, rfl, hq 4 (by decide) (by decide) (by decide) (by decide)⟩)
          ⟨10, rfl, rfl, hq 10 (by decide) (by decide) (by decide) (by decide)⟩
      · exact .tail (.single ⟨8, rfl, rfl, hq 8 (by decide) (by decide) (by decide) (by decide)⟩)
          ⟨10, rfl, rfl, hq 10 (by decide) (by decide) (by decide) (by decide)⟩
      · exact .single ⟨10, rfl, rfl, hq 10 (by decide) (by decide) (by decide) (by decide)⟩
    · fin_cases v
      · rfl
      · exact .tail (.single ⟨2, rfl, rfl, hq 2 (by decide) (by decide) (by decide) (by decide)⟩)
          ⟨9, rfl, rfl, hq 9 (by decide) (by decide) (by decide) (by decide)⟩
      · exact .single ⟨4, rfl, rfl, hq 4 (by decide) (by decide) (by decide) (by decide)⟩
      · exact .tail (.single ⟨8, rfl, rfl, hq 8 (by decide) (by decide) (by decide) (by decide)⟩)
          ⟨9, rfl, rfl, hq 9 (by decide) (by decide) (by decide) (by decide)⟩
      · exact .single ⟨9, rfl, rfl, hq 9 (by decide) (by decide) (by decide) (by decide)⟩
  wilson_paths := mixG_paths f anti m s
  no_target_leg := by
    have hx : ∀ v, (mixG f anti m s).LegVertexOK v → v = (4 : Fin 5) := fun v hv => by
      fin_cases v <;> simp_all [CutGraph.LegVertexOK]
    cases m
    · exact noTargetLegCorrection_of_two_lines _ (x := (4 : Fin 5)) (l := (9 : Fin 12)) (l' := (11 : Fin 12)) hx
        (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e)) rfl rfl (by simp) (by simp) (by simp) (by simp)
    · exact noTargetLegCorrection_of_two_lines _ (x := (4 : Fin 5)) (l := (10 : Fin 12)) (l' := (11 : Fin 12)) hx
        (fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e)) rfl rfl (by simp) (by simp) (by simp) (by simp)

/-- **[P4.h10.c.r9]** The graphs [P4.h10.c.d43] are PDF graphs of their operator. -/
theorem wilG_isPDF (f : Fin nf) (anti : Bool) (c : Option Bool) : (wilG f anti c).IsPDF (ladderParton f anti) where
  wf :=
    { no_external := by intro h; rcases c with _ | _ <;> fin_cases h <;> simp
      dual := by intro h; cases anti <;> rcases c with _ | _ <;> fin_cases h <;> rfl
      no_target_selfloop := by intro h; rcases c with _ | _ <;> fin_cases h <;> simp
      signature := by
        intro v sig hsig
        cases anti <;> fin_cases v
        all_goals first
          | (cases hsig; done)
          | exact .inr ⟨_, rfl, rfl⟩
          | (cases hsig; exact .inl rfl)
      ct_pos := by intro v j; fin_cases v <;> simp [VertexKind.ctOrder]
      connected := FGraph.connected_of_root _ 0 fun v => by
        rcases c with _ | _
        all_goals
          fin_cases v
          · rfl
          · exact .single ⟨0, rfl, rfl⟩
          · exact .single ⟨1, rfl, rfl⟩
          · exact .single ⟨2, rfl, rfl⟩
          · exact .single ⟨3, rfl, rfl⟩ }
  one_target := Finset.card_eq_one.mpr ⟨0, by
    ext v; fin_cases v <;> simp [CutGraph.verticesOfKind]⟩
  ops := ⟨1, 2, fun e => Nat.ne_of_beq_eq_false rfl (congrArg Fin.val e), rfl, rfl, rfl, rfl, by
    intro u b hu; fin_cases u <;> simp_all⟩
  no_current := by intro v; fin_cases v <;> rfl
  op_orient := by
    intro h hk he; cases anti <;> fin_cases h <;> simp_all [ladderParton, Parton.toField, FieldKind.dual]
  cut_ok := by intro h _; cases anti <;> fin_cases h <;> trivial
  target_side := by intro v hv; fin_cases v <;> simp_all
  wilson_reach := by
    intro v t ht
    have h : t = 0 := by fin_cases t <;> simp_all
    subst t
    have hq : ∀ h : Fin 14, h = 4 ∨ h = 6 ∨ h = 10 ∨ h = 13 → ¬ (wilG f anti c).IsCutEikonal h := by
      rintro h (rfl | rfl | rfl | rfl) hc <;> have := hc.2 <;> cases anti <;> simp [FieldKind.dual] at this
    rcases c with _ | _
    all_goals
      fin_cases v
      · rfl
      · exact .single ⟨4, rfl, rfl, hq 4 (by simp)⟩
      · exact .single ⟨6, rfl, rfl, hq 6 (by simp)⟩
      · exact .single ⟨10, rfl, rfl, hq 10 (by simp)⟩
      · exact .single ⟨13, rfl, rfl, hq 13 (by simp)⟩
  wilson_paths := wilG_paths f anti c
  no_target_leg := CutGraph.noTargetLegCorrection_of_forall _ fun v hv => by
    fin_cases v <;> simp [CutGraph.LegVertexOK] at hv

/-- **[P4.h10.c.r9a]** The power of `g_s` of the graphs [P4.h10.c.d42]. -/
theorem mixG_gPower (f : Fin nf) (anti m s : Bool) : (mixG f anti m s).g.gPower = 2 := by
  simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[P4.h10.c.r9b]** The power of `g_s` of the graphs [P4.h10.c.d43]. -/
theorem wilG_gPower (f : Fin nf) (anti : Bool) (c : Option Bool) : (wilG f anti c).g.gPower = 2 := by
  simp [FGraph.gPower, Fin.sum_univ_five, VertexKind.gPower]

/-- **[P4.h10.c.r10]** Every representative is an order-two PDF graph of its operator. -/
theorem PdfTwoShape.graph_mem_pdfGraphs (f : Fin nf) (anti : Bool) (S : PdfTwoShape) :
    S.graph f anti ∈ pdfGraphs nf (ladderParton f anti) 2 := by
  rcases S with _ | ⟨m, s⟩ | c
  · exact pdfLadder_mem_pdfGraphs f anti
  · simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨mixG_isPDF f anti m s, mixG_gPower f anti m s⟩
  · simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨wilG_isPDF f anti c, wilG_gPower f anti c⟩

/-- **[P4.h10.c.r11]** All labellings of the representatives are order-two PDF graphs of the operator. -/
theorem PdfTwoShape.labellings_subset (f : Fin nf) (anti : Bool) (S : PdfTwoShape) :
    CtGraphs.labellings (S.graph f anti) ⊆ pdfGraphs nf (ladderParton f anti) 2 := by
  intro Γ hΓ
  obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  have h₀ := S.graph_mem_pdfGraphs f anti
  simp only [pdfGraphs, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h₀ ⊢
  exact ⟨h₀.1.relabel σV σH, (CutGraph.gPower_relabel _ _ _).trans h₀.2⟩

/-! ### Frames of the representatives -/

/-- **[P4.h10.c.r12]** The ladder has the pattern `lad`. -/
theorem ladder_frame (f : Fin nf) (anti : Bool) :
    ∃ V N, Frame (pdfLadder f anti) f anti V N (some f) (some f) true false ∧
      HasPat (pdfLadder f anti) V N Std.lad.pat := by
  have hc : ∀ h : Fin 12, repVtx h ≠ 0 → ∃ i : Fin 10, h = (![3, 2, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 10 → Fin 12) i := by
    decide
  refine ⟨(id : Fin 5 → Fin 5), (![3, 2, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 10 → Fin 12),
    ⟨Function.bijective_id, fun i => ?_, fun i => ?_, ?_, fun i => ?_, fun h hh => ?_, fun i => ?_⟩, ⟨?_, ?_⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · exact (by decide : Function.Injective (![3, 2, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 10 → Fin 12))
  · fin_cases i <;> rfl
  · exact hc h fun h0 => hh (by
      change (![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .qqg f, .qqg f] :
        Fin 5 → VertexKind nf) (repVtx h) = _
      rw [h0]; rfl)
  · cases anti <;> fin_cases i <;> rfl
  · exact (by decide : ∀ i j, Std.lad.pat i = some j →
      (![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12)
        ((![3, 2, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 10 → Fin 12) i) =
        (![3, 2, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 10 → Fin 12) j)
  · exact (by decide : ∀ i, Std.lad.pat i = none →
      repVtx ((![7, 9, 5, 6, 10, 2, 3, 0, 11, 1, 4, 8] : Fin 12 → Fin 12)
        ((![3, 2, 4, 5, 6, 7, 8, 9, 10, 11] : Fin 10 → Fin 12) i)) = 0)

/-- **[P4.h10.c.r13]** The graphs [P4.h10.c.d42] have the pattern `mix`. -/
theorem mixG_frame (f : Fin nf) (anti m s : Bool) :
    ∃ V N, Frame (mixG f anti m s) f anti V N none (some f) s m ∧ HasPat (mixG f anti m s) V N (Std.mix m).pat := by
  have hc : ∀ h : Fin 12, (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h ≠ 0 →
      ∃ i : Fin 10, h = (![2, 3, 4, 5, 6, 7, 8, 10, 9, 11] : Fin 10 → Fin 12) i := by decide
  refine ⟨(id : Fin 5 → Fin 5), (![2, 3, 4, 5, 6, 7, 8, 10, 9, 11] : Fin 10 → Fin 12),
    ⟨Function.bijective_id, fun i => ?_, fun i => ?_, ?_, fun i => ?_, fun h hh => ?_, fun i => ?_⟩, ⟨?_, ?_⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · exact (by decide : Function.Injective (![2, 3, 4, 5, 6, 7, 8, 10, 9, 11] : Fin 10 → Fin 12))
  · fin_cases i <;> rfl
  · exact hc h fun h0 => hh (by
      change (![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .eikonalG, .qqg f] :
        Fin 5 → VertexKind nf) ((![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) h) = _
      rw [h0]; rfl)
  · cases anti <;> fin_cases i <;> rfl
  · exact (by decide +revert : ∀ i j, (Std.mix m).pat i = some j →
      (if m then ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] else ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8] :
        Fin 12 → Fin 12) ((![2, 3, 4, 5, 6, 7, 8, 10, 9, 11] : Fin 10 → Fin 12) i) =
        (![2, 3, 4, 5, 6, 7, 8, 10, 9, 11] : Fin 10 → Fin 12) j)
  · exact (by decide +revert : ∀ i, (Std.mix m).pat i = none →
      (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5)
        ((if m then ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] else ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8] :
          Fin 12 → Fin 12) ((![2, 3, 4, 5, 6, 7, 8, 10, 9, 11] : Fin 10 → Fin 12) i)) = 0)

/-- **[P4.h10.c.d45]** Numbering of the half-edges of [P4.h10.c.d43]. -/
def wilN (c : Option Bool) : Fin 10 → Fin 14 :=
  if c.isSome then ![4, 5, 6, 7, 8, 9, 10, 11, 12, 13] else ![4, 5, 6, 7, 8, 9, 10, 12, 11, 13]

/-- **[P4.h10.c.r14]** The graphs [P4.h10.c.d43] have the pattern `wil false`. -/
theorem wilG_frame (f : Fin nf) (anti : Bool) (c : Option Bool) :
    ∃ V N, Frame (wilG f anti c) f anti V N none none (c.getD true) (c.getD false) ∧
      HasPat (wilG f anti c) V N (Std.wil false).pat := by
  have hc : ∀ (c : Option Bool) (h : Fin 14), (![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5) h ≠ 0 →
      ∃ i : Fin 10, h = wilN c i := by decide
  refine ⟨(id : Fin 5 → Fin 5), wilN c,
    ⟨Function.bijective_id, fun i => ?_, fun i => ?_, ?_, fun i => ?_, fun h hh => ?_, fun i => ?_⟩, ⟨?_, ?_⟩⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
  · exact (by decide : ∀ c, Function.Injective (wilN c)) c
  · rcases c with _ | _ <;> fin_cases i <;> rfl
  · exact hc c h fun h0 => hh (by
      change (![.target, .pdfOp (ladderParton f anti), .pdfOp (ladderParton f anti), .eikonalG, .eikonalG] :
        Fin 5 → VertexKind nf) ((![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5) h) = _
      rw [h0]; rfl)
  · cases anti <;> rcases c with _ | _ <;> fin_cases i <;> rfl
  · exact (by decide : ∀ (c : Option Bool) (i j), (Std.wil false).pat i = some j →
      (if c.isSome then ![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3]
        else ![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3] : Fin 14 → Fin 14) (wilN c i) = wilN c j) c
  · exact (by decide : ∀ (c : Option Bool) (i), (Std.wil false).pat i = none →
      (![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5)
        ((if c.isSome then ![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3]
          else ![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3] : Fin 14 → Fin 14) (wilN c i)) = 0) c

/-! ### Disjoint classes -/

/-- **[P4.h10.c.r15]** Kinds with sides are the same in two graphs with a common labelling. -/
theorem side_vtx_of_mem {Γ Γ₀ Γ₁ : CutGraph nf} (h0 : Γ ∈ CtGraphs.labellings Γ₀) (h1 : Γ ∈ CtGraphs.labellings Γ₁)
    {k : VertexKind nf} {s : Bool} (h : ∃ v, Γ₀.g.kind v = k ∧ Γ₀.side v = s) :
    ∃ v, Γ₁.g.kind v = k ∧ Γ₁.side v = s := by
  obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem h0
  obtain ⟨τV, τH, he⟩ := exists_relabel_of_mem h1
  obtain ⟨v, h1, h2⟩ := h
  have : ∃ v, (Γ₀.relabel σV σH).g.kind v = k ∧ (Γ₀.relabel σV σH).side v = s :=
    ⟨σV v, by simpa [CutGraph.relabel] using h1, by simpa [CutGraph.relabel] using h2⟩
  first | rw [he] at this | rw [← he] at this
  obtain ⟨w, h3, h4⟩ := this
  exact ⟨τV.symm w, by simpa [CutGraph.relabel] using h3, by simpa [CutGraph.relabel] using h4⟩

/-- **[P4.h10.c.d46]** Whether a shape has an `eikonalG` (`true`) or `qqg` (`false`) vertex on side `s`. -/
def PdfTwoShape.has : PdfTwoShape → Bool → Bool → Bool
  | .ladder, e, _ => !e
  | .mixed m s', e, s => bif e then s == s' else s == m
  | .wilson none, e, _ => e
  | .wilson (some b), e, s => e && s == b

/-- **[P4.h10.c.r16]** The data [P4.h10.c.d46] are those of the representative. -/
theorem PdfTwoShape.has_iff (f : Fin nf) (anti : Bool) (S : PdfTwoShape) (e s : Bool) :
    S.has e s = true ↔ ∃ v, (S.graph f anti).g.kind v = iKind (bif e then none else some f) ∧
      (S.graph f anti).side v = s := by
  have h5 : ∀ (k : Fin 5 → VertexKind nf) (d : Fin 5 → Bool) (K : VertexKind nf),
      (∃ v, k v = K ∧ d v = s) ↔ (k 0 = K ∧ d 0 = s) ∨ (k 1 = K ∧ d 1 = s) ∨ (k 2 = K ∧ d 2 = s) ∨
        (k 3 = K ∧ d 3 = s) ∨ (k 4 = K ∧ d 4 = s) := by
    intro k d K
    constructor
    · rintro ⟨v, hv⟩; fin_cases v <;> tauto
    · rintro (h | h | h | h | h)
      exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩, ⟨3, h⟩, ⟨4, h⟩]
  rcases S with _ | ⟨m, s'⟩ | c
  · refine Iff.trans ?_ (h5 (pdfLadder f anti).g.kind (pdfLadder f anti).side _).symm
    cases e <;> cases s <;> simp [PdfTwoShape.has, iKind]
  · refine Iff.trans ?_ (h5 (mixG f anti m s').g.kind (mixG f anti m s').side _).symm
    cases e <;> cases s <;> cases m <;> cases s' <;> simp [PdfTwoShape.has, iKind]
  · refine Iff.trans ?_ (h5 (wilG f anti c).g.kind (wilG f anti c).side _).symm
    rcases c with _ | b
    · cases e <;> cases s <;> simp [PdfTwoShape.has, iKind]
    · cases e <;> cases s <;> cases b <;> simp [PdfTwoShape.has, iKind]

/-- **[P4.h10.c.r17]** The labelling classes of the representatives are disjoint. -/
theorem PdfTwoShape.eq_of_mem_labellings {Γ : CutGraph nf} {f : Fin nf} {anti : Bool} {S S' : PdfTwoShape}
    (h : Γ ∈ CtGraphs.labellings (S.graph f anti)) (h' : Γ ∈ CtGraphs.labellings (S'.graph f anti)) : S = S' := by
  have key : ∀ S S' : PdfTwoShape, (∀ e s, S.has e s = true ↔ S'.has e s = true) → S = S' := by decide
  refine key S S' fun e s => ?_
  rw [S.has_iff f anti, S'.has_iff f anti]
  exact ⟨side_vtx_of_mem h h', side_vtx_of_mem h' h⟩

/-! ### Number of labellings -/

/-- **[P4.h10.c.d47]** The vertex is joined to a left operator. -/
def NearOp (Γ : CutGraph nf) (v : Fin Γ.g.nV) : Prop :=
  ∃ h, Γ.g.vtx h = v ∧ (∃ a, Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .pdfOp a) ∧ Γ.side (Γ.g.vtx (Γ.g.pair h)) = true

/-- **[P4.h10.c.r18]** Rigid graphs have `nV! nH!` labellings: as [R.15a.3.p2j.h3] with the additional vertex datum
[P4.h10.c.d47]. -/
theorem card_labellings_of_rigid_near (Γ₀ : CutGraph nf)
    (hV : ∀ v w, Γ₀.g.kind v = Γ₀.g.kind w → Γ₀.side v = Γ₀.side w → (NearOp Γ₀ v ↔ NearOp Γ₀ w) → v = w)
    (hH : ∀ a b, Γ₀.g.vtx a = Γ₀.g.vtx b →
      Γ₀.g.vtx (Γ₀.g.pair a) = Γ₀.g.vtx (Γ₀.g.pair b) → Γ₀.g.field a = Γ₀.g.field b → a = b) :
    (CtGraphs.labellings Γ₀).card = Nat.factorial Γ₀.g.nV * Nat.factorial Γ₀.g.nH := by
  classical
  have near : ∀ (σV : Equiv.Perm (Fin Γ₀.g.nV)) (σH : Equiv.Perm (Fin Γ₀.g.nH)) (u : Fin Γ₀.g.nV),
      NearOp (Γ₀.relabel σV σH) u ↔ NearOp Γ₀ (σV.symm u) := by
    intro σV σH u
    constructor
    · rintro ⟨h, h1, h2, h3⟩
      refine ⟨σH.symm h, ?_, by simpa [CutGraph.relabel] using h2, by simpa [CutGraph.relabel] using h3⟩
      rw [← h1]; simp [CutGraph.relabel]
    · rintro ⟨h, h1, h2, h3⟩
      refine ⟨σH h, ?_, by simpa [CutGraph.relabel] using h2, by simpa [CutGraph.relabel] using h3⟩
      simp [CutGraph.relabel, h1]
  have inj : Function.Injective
      fun σ : Equiv.Perm (Fin Γ₀.g.nV) × Equiv.Perm (Fin Γ₀.g.nH) => Γ₀.relabel σ.1 σ.2 := by
    rintro ⟨σV, σH⟩ ⟨τV, τH⟩ heq
    simp only at heq
    have hn := congrArg (fun Γ' : CutGraph nf => fun n : ℕ => ∃ h : n < Γ'.g.nV, NearOp Γ' ⟨n, h⟩) heq
    have hv := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nV then some (Γ'.g.kind ⟨n, h⟩, Γ'.side ⟨n, h⟩) else none) heq
    have hh := congrArg (fun Γ' : CutGraph nf => fun n : ℕ =>
      if h : n < Γ'.g.nH then some ((Γ'.g.vtx ⟨n, h⟩ : ℕ),
        (Γ'.g.vtx (Γ'.g.pair ⟨n, h⟩) : ℕ), Γ'.g.field ⟨n, h⟩) else none) heq
    have hV' : σV.symm = τV.symm := by
      ext u
      have hu : (u : ℕ) < Γ₀.g.nV := u.isLt
      have h1 := congrFun hv u.val
      simp only [CutGraph.relabel, hu, ↓reduceDIte, Fin.eta, Option.some.injEq, Prod.mk.injEq] at h1
      have h2 : NearOp (Γ₀.relabel σV σH) u ↔ NearOp (Γ₀.relabel τV τH) u := by
        have this : (∃ h : u.val < Γ₀.g.nV, NearOp (Γ₀.relabel σV σH) ⟨u.val, h⟩) =
            (∃ h : u.val < Γ₀.g.nV, NearOp (Γ₀.relabel τV τH) ⟨u.val, h⟩) := congrFun hn u.val
        exact ⟨fun h => (this.mp ⟨hu, h⟩).2, fun h => (this.mpr ⟨hu, h⟩).2⟩
      rw [near, near] at h2
      exact congrArg Fin.val (hV _ _ h1.1 h1.2 h2)
    have hσV : σV = τV := by rw [← σV.symm_symm, hV', τV.symm_symm]
    subst hσV
    have hH' : σH.symm = τH.symm := by
      ext h
      have hu : (h : ℕ) < Γ₀.g.nH := h.isLt
      have := congrFun hh h.val
      simp only [CutGraph.relabel, hu, ↓reduceDIte, Fin.eta, Option.some.injEq,
        Prod.mk.injEq, Equiv.symm_apply_apply, Fin.val_inj, EmbeddingLike.apply_eq_iff_eq] at this
      exact congrArg Fin.val (hH _ _ this.1 this.2.1 this.2.2)
    have hσH : σH = τH := by rw [← σH.symm_symm, hH', τH.symm_symm]
    rw [hσH]
  rw [CtGraphs.labellings, Finset.card_image_of_injective _ inj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_perm, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin]

/-- **[P4.h10.c.d48]** The number of half-edges of a representative. -/
def PdfTwoShape.legs : PdfTwoShape → ℕ
  | .wilson _ => 14
  | _ => 12

/-- **[P4.h10.c.r19] Number of labellings** of each class: `5! 12!` for the ladder and the graphs with a gluon
between quark and Wilson line, `5! 14!` for the graphs with two target gluons. -/
theorem PdfTwoShape.card_labellings (f : Fin nf) (anti : Bool) (S : PdfTwoShape) :
    (CtGraphs.labellings (S.graph f anti)).card = Nat.factorial 5 * Nat.factorial S.legs := by
  rcases S with _ | ⟨m, s⟩ | c
  · exact card_labellings_pdfLadder f anti
  · refine CtGraphs.card_labellings_of_rigid_incidence (mixG f anti m s) ?_ ?_
    · intro v w
      change Fin 5 at v w
      fin_cases v <;> fin_cases w <;> simp
    · intro a b h1 h2 _
      exact (by decide +kernel : ∀ (m : Bool) (a b : Fin 12),
        (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) a =
          (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5) b →
        (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5)
          ((if m then ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] else ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8] :
            Fin 12 → Fin 12) a) =
          (![0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 12 → Fin 5)
          ((if m then ![9, 4, 10, 6, 1, 7, 3, 5, 11, 0, 2, 8] else ![2, 10, 0, 6, 9, 7, 3, 5, 11, 4, 1, 8] :
            Fin 12 → Fin 12) b) → a = b) m a b h1 h2
  · refine card_labellings_of_rigid_near (wilG f anti c) ?_ ?_
    · have h3 : NearOp (wilG f anti c) (3 : Fin 5) := by
        rcases c with _ | _ <;> exact ⟨(8 : Fin 14), rfl, ⟨_, rfl⟩, rfl⟩
      have h4 : ¬ NearOp (wilG f anti c) (4 : Fin 5) := by
        rintro ⟨h, h1, ⟨a, h2⟩, h3⟩
        change Fin 14 at h
        rcases c with _ | _ <;> fin_cases h <;> simp at h1 h2 h3
      intro v w hk hs hn
      change Fin 5 at v w
      fin_cases v <;> fin_cases w <;> first
        | rfl
        | (exfalso; exact h4 (hn.1 h3))
        | (exfalso; exact h4 (hn.2 h3))
        | (exfalso; simp at hk; done)
        | (exfalso; simp at hs; done)
    · intro a b h1 h2 _
      exact (by decide +kernel : ∀ (c : Option Bool) (a b : Fin 14),
        (![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5) a =
          (![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5) b →
        (![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5)
          ((if c.isSome then ![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3]
            else ![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3] : Fin 14 → Fin 14) a) =
          (![0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 3, 4, 4, 4] : Fin 14 → Fin 5)
          ((if c.isSome then ![4, 6, 10, 13, 0, 8, 1, 12, 5, 11, 2, 9, 7, 3]
            else ![4, 6, 10, 13, 0, 8, 1, 11, 5, 12, 2, 7, 9, 3] : Fin 14 → Fin 14) b) → a = b) c a b h1 h2

end PdfTwo

end DISFact
