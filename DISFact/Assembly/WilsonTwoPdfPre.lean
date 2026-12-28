import DISFact.Assembly.WilsonTwoSumPdf

/-!
# [P4.h12.b] Pre-integrand of the PDF graphs with two gluons on the Wilson line

At fixed loop momenta the pre-integrand of `wilG` [P4.h10.c.d43] is a constant times the two Wilson poles [P4.h12.b.d5] times the
contracted four-leg target amplitude [P4.h12.b.d10], for the three gluon placements and both flows.
-/

namespace DISFact

namespace OrderTwo

open _root_.DISFact.PdfTwo (wilG)
open _root_.DISFact.GE CtGraphs OrderOne

variable {nf : ℕ}

/-- **[P4.h12.b.d19]** The two quark half-edges of the chain of `wilG`. -/
def wilEnds (anti : Bool) : Fin 14 × Fin 14 := if anti then (1, 4) else (0, 6)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.e1]** The PDF chain [GE.E32] of `wilG`. -/
theorem pdfChain_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c)) {ξ : ℝ}
    (hk : t.kin.pdf = some (ladderParton f anti, ξ)) (hp : t.pairProj = []) :
    pdfChain t = some ([(wilEnds anti).1], [(wilEnds anti).2], 1) := by
  refine pdfChain_of_direct t (a := ladderParton f anti) (ξ := ξ) (vT := (0 : Fin 5)) (vA := if anti then (2 : Fin 5) else (1 : Fin 5))
    (vB := if anti then (1 : Fin 5) else (2 : Fin 5)) hk (by cases anti <;> simp [ladderParton]) hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro v; fin_cases v <;> simp
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · intro v
    cases anti <;> fin_cases v <;> simp (config := {decide := true}) [isPdfOp, ladderParton]
  · cases anti
    · exact (by decide : (1 : Fin 5) ≠ 2)
    · exact (by decide : (2 : Fin 5) ≠ 1)
  · cases anti <;> rfl
  · cases anti <;> rfl
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · rcases c with _ | _ | _ <;> cases anti <;> rfl
  · intro v
    fin_cases v
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)

set_option maxHeartbeats 1600000 in
/-- **[P4.h12.b.e2]** The Dirac matrix of `wilG`: the couplings of the two Wilson vertices, `n·A` for both gluons, and `γ⁺/2`. -/
theorem pdfTargetMatD_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (t : Term (wilG f anti c)) (hins : ∀ h, t.ins h = 1)
    (H : HardSplit (wilG f anti c)) (η : ℝ) (d : ℂ) (μT : Fin 14 → Fin 4) :
    pdfTargetMatD t H η d [(wilEnds anti).1] [(wilEnds anti).2] 1 μT =
      (wilCoupling c * (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 3)))) • ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)) := by
  have hI : innerGluonReps (Γ := wilG f anti c) = [] := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have hG : tgtGluonReps (Γ := wilG f anti c) = [(2 : Fin 14), (3 : Fin 14)] := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  have hE : (List.finRange (wilG f anti c).g.nV).filter (fun v => (wilG f anti c).g.kind v == .eikonalG) =
      [(3 : Fin 5), (4 : Fin 5)] := rfl
  let e : Fin 14 → GEnd := fun h => .lin [(1, [Chain.Atom.vec (Chain.basisSlot (μT h))])]
  have h2 : tgtGluonEntry (Γ := wilG f anti c) μT (2 : Fin 14) = ((2 : Fin 14), (1, e 2, e 2)) := rfl
  have h3 : tgtGluonEntry (Γ := wilG f anti c) μT (3 : Fin 14) = ((3 : Fin 14), (1, e 3, e 3)) := rfl
  have f3 : findField (wilG f anti c) (3 : Fin 5) .gluon 0 = some (10 : Fin 14) := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  have f4 : findField (wilG f anti c) (4 : Fin 5) .gluon 0 = some (13 : Fin 14) := by
    rcases c with _ | _ | _ <;> cases anti <;> rfl
  have p2 : (wilG f anti c).g.pair (2 : Fin 14) = (10 : Fin 14) := by rcases c with _ | _ | _ <;> rfl
  have p3 : (wilG f anti c).g.pair (3 : Fin 14) = (13 : Fin 14) := by rcases c with _ | _ | _ <;> rfl
  have v3 : eikVertexD (Γ := wilG f anti c) [((2 : Fin 14), (1, e 2, e 2)), ((3 : Fin 14), (1, e 3, e 3))] (3 : Fin 5) =
      Chain.sideConj (c.getD true) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2)) := by
    have hs : ([((2 : Fin 14), ((1 : ℂ), e 2, e 2)), ((3 : Fin 14), ((1 : ℂ), e 3, e 3))]).find?
        (fun z => z.1 == (10 : Fin 14) || (wilG f anti c).g.pair z.1 == (10 : Fin 14)) = some ((2 : Fin 14), ((1 : ℂ), e 2, e 2)) := by
      rcases c with _ | _ | _ <;> rfl
    have hl : ndotLine [((1 : ℂ), [Chain.Atom.vec (Chain.basisSlot (μT 2))])] =
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2)) := by
      simp only [ndotLine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
    unfold eikVertexD
    rw [f3]
    dsimp only
    erw [hs]
    exact congrArg₂ (· * ·) (by rcases c with _ | _ | _ <;> rfl) hl
  have v4 : eikVertexD (Γ := wilG f anti c) [((2 : Fin 14), (1, e 2, e 2)), ((3 : Fin 14), (1, e 3, e 3))] (4 : Fin 5) =
      Chain.sideConj (c.getD false) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 3)) := by
    have hs : ([((2 : Fin 14), ((1 : ℂ), e 2, e 2)), ((3 : Fin 14), ((1 : ℂ), e 3, e 3))]).find?
        (fun z => z.1 == (13 : Fin 14) || (wilG f anti c).g.pair z.1 == (13 : Fin 14)) = some ((3 : Fin 14), ((1 : ℂ), e 3, e 3)) := by
      rcases c with _ | _ | _ <;> rfl
    have hl : ndotLine [((1 : ℂ), [Chain.Atom.vec (Chain.basisSlot (μT 3))])] =
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 3)) := by
      simp only [ndotLine, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul, add_zero]
    unfold eikVertexD
    rw [f4]
    dsimp only
    erw [hs]
    exact congrArg₂ (· * ·) (by rcases c with _ | _ | _ <;> rfl) hl
  have q1 : quarkLineD t H η (wilEnds anti).1 = fone :=
    quarkLineD_target t hins H η (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  have q2 : quarkLineD t H η (wilEnds anti).2 = fone :=
    quarkLineD_target t hins H η (by rcases c with _ | _ | _ <;> cases anti <;> rfl)
  have hl : pdfLineD t H η [(wilEnds anti).1] [(wilEnds anti).2] 1
      [((2 : Fin 14), (1, e 2, e 2)), ((3 : Fin 14), (1, e 3, e 3))] =
      [((wilCoupling c * (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 2)) *
        DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (μT 3)))) * (1 / 2 : ℂ), [Chain.Atom.vec (cvec ⟨0, 1, 0⟩)])] := by
    unfold pdfLineD
    rw [hE]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, v3, v4, chainElemsD, List.reverse_nil,
      List.flatMap_nil, List.nil_append, q1, q2]
    simp only [fmul, fone, fsmul, pdfJunction, List.foldr_cons, List.foldr_nil, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil, one_mul, mul_one]
    refine congrArg (fun z : ℂ => [(z, [Chain.Atom.vec (cvec ⟨0, 1, 0⟩)])]) ?_
    rw [wilCoupling]; ring
  unfold pdfTargetMatD
  rw [hI, hG]
  simp only [List.map_nil, List.map_cons, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.nil_append, h2, h3]
  rw [hl, flatMatD_vec, mul_smul]
  rfl

/-- **[P4.h12.b.d20]** Labelling factor and couplings of both representatives. -/
noncomputable def twoConst : ℂ := 1 / ((Nat.factorial 5 : ℂ) * (Nat.factorial 14 : ℂ)) * (4 * Real.pi) ^ 2

/-- **[P4.h12.b.e3]** `wilG` has no closed fermion loop. -/
theorem closedFermionLoops_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) : closedFermionLoops (Γ := wilG f anti c) = 0 := by
  have hacyclic : ∀ h : Fin (wilG f anti c).g.nH, h ∉ walkQuark (wilG f anti c).g.nH h := by
    rcases c with _ | _ | _ <;> cases anti <;> intro h <;> fin_cases h <;> simp (config := {decide := true})
      [walkQuark, nextQuark, findField, hList, List.finRange_succ, List.filter, FieldKind.dual]
  exact closedFermionLoops_eq_zero_of_oneWay (a := anti) hacyclic (by rcases c with _ | _ | _ <;> cases anti <;> rfl)

/-- **[P4.h12.b.13] Pre-integrand of the PDF graph with two gluons on the Wilson line.** `P` are its two poles, from
[P4.h12.b.7a]–[P4.h12.b.7c]. -/
theorem preIntegrandD_wilG (f : Fin nf) (anti : Bool) (c : Option Bool) (k : Kin nf) {ξ : ℝ}
    (hk : k.pdf = some (ladderParton f anti, ξ)) (R : MomentumRouting (wilG f anti c)) (L : FullLoop (wilG f anti c))
    (η : ℝ) (d : ℂ) {K g₁ g₂ : LC} {P : ℂ}
    (h0 : (Term.base k R).vertexMom (0 : Fin 14) L = (twoLegs c K g₁ g₂).1)
    (h1 : lcNeg ((Term.base k R).vertexMom (1 : Fin 14) L) = (twoLegs c K g₁ g₂).2)
    (h2 : (if c.getD true then (Term.base k R).vertexMom (2 : Fin 14) L else lcNeg ((Term.base k R).vertexMom (2 : Fin 14) L)) = g₁)
    (h3 : (if c.getD false then (Term.base k R).vertexMom (3 : Fin 14) L else lcNeg ((Term.base k R).vertexMom (3 : Fin 14) L)) = g₂)
    (hP : eikLinesD (Term.base k R) ⟨0, L, 0, true⟩ η * wilCoupling c = (4 * Real.pi) ^ 2 * P) :
    preIntegrandD (Term.base k R) ⟨0, L, 0, true⟩ η d = twoConst * (P * twoSum k.T f anti c K g₁ g₂) := by
  have hft : (Term.base k R).factorTerm = Term.base k R := by unfold Term.factorTerm; simp [Term.base]
  have hc := pdfChain_wilG f anti c (Term.base k R) hk rfl
  have ht : ((List.finRange (wilG f anti c).g.nV).find? fun v => (wilG f anti c).g.kind v == .target) = some (0 : Fin 5) := rfl
  have hl : pdfGluonLegTarget (Γ := wilG f anti c) (0 : Fin 5) = true := by rcases c with _ | _ | _ <;> cases anti <;> rfl
  have hs := sum_wilG f anti c (Term.base k R) (Term.base k R) rfl L h0 h1 h2 h3
    (fun s0 s1 μ₁ μ₂ => DiracModel4.g (cvec wilsonDir) (Chain.basisSlot μ₂) * wardProj anti s0 s1 μ₁)
  unfold preIntegrandD
  rw [ite_eq_left (by simp [Term.base, hk])]
  unfold pdfPreIntegrandD
  rw [hc, ht]
  simp only [List.head?_cons, List.getLast?_singleton, hft, hl, ite_true, closedFermionLoops_wilG, pow_zero, mul_one]
  have e : ∀ σ : Assign (wilG f anti c), colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L (0 : Fin 5) *
      pdfTargetMatD (Term.base k R) ⟨0, L, 0, true⟩ η d [(wilEnds anti).1] [(wilEnds anti).2] 1
        (fun h => spin4 ((wilG f anti c).g.field h) (σ h).1)
        (spin4 ((wilG f anti c).g.field ((wilG f anti c).g.pair (wilEnds anti).2)) (σ ((wilG f anti c).g.pair (wilEnds anti).2)).1)
        (spin4 ((wilG f anti c).g.field (wilEnds anti).1) (σ (wilEnds anti).1).1) =
      wilCoupling c * (colorFactorD (Term.base k R) σ * targetFactor (Term.base k R) σ L (0 : Fin 5) *
        (DiracModel4.g (cvec wilsonDir) (Chain.basisSlot (spin4 ((wilG f anti c).g.field (3 : Fin 14)) (σ (3 : Fin 14)).1)) *
          wardProj anti (spin4 ((wilG f anti c).g.field (0 : Fin 14)) (σ (0 : Fin 14)).1)
            (spin4 ((wilG f anti c).g.field (1 : Fin 14)) (σ (1 : Fin 14)).1)
            (spin4 ((wilG f anti c).g.field (2 : Fin 14)) (σ (2 : Fin 14)).1))) := by
    intro σ
    rw [pdfTargetMatD_wilG f anti c (Term.base k R) (fun _ => rfl), Matrix.smul_apply, smul_eq_mul]
    have key : ∀ (C w a b g : ℂ), C * (w * (a * b) * g) = w * (C * (b * (a * g))) := fun C w a b g => by ring
    rcases c with _ | _ | _ <;> cases anti <;> exact key _ _ _ _ _
  refine (congrArg _ ((Finset.sum_congr rfl fun σ _ => e σ).trans ((Finset.mul_sum _ _ _).symm.trans
    (congrArg (wilCoupling c * ·) hs)))).trans ?_
  change _ = twoConst * (P * ∑ x : TwoIdx, _)
  refine (mul_assoc _ _ _).trans ?_
  unfold twoConst
  have key : ∀ z E W S : ℂ, E * W = (4 * Real.pi) ^ 2 * P → z * (E * (W * S)) = z * (4 * Real.pi) ^ 2 * (P * S) := by
    intro z E W S h; linear_combination (z * S) * h
  exact key _ _ _ _ hP

end OrderTwo

end DISFact
