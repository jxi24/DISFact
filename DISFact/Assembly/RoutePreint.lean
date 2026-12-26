import DISFact.Assembly.RouteTransport

/-!
# [R.15a.3.p2.v75] The pre-integrand along a signed loop relabelling

The pre-integrand [GE.E26] reads the loop momenta only through `propMom` [GE.12c], `vertexMom`
[GE.12b] and the regulated coefficient `ltCoeff` [GE.E21a]. All three transport along the
term transport [R.15a.3.p2.v72], so [GE.E26] does, for any graph.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

namespace LoopFlip

variable {R R' : MomentumRouting Γ} (L : LoopFlip R R')

/-- **[R.15a.3.p2.v75a]** A regulated direction [GE.E21] of `R'` seen on `R`. -/
def dirOf (dir : Fin Γ.g.loops → ℤ) : Fin Γ.g.loops → ℤ := fun j => L.s j * dir (L.e j)

/-- **[R.15a.3.p2.v75b]** A hard-loop split [GE.E21] of `R'` seen on `R`. -/
noncomputable def split (H : HardSplit Γ) : HardSplit Γ :=
  ⟨L.dirOf H.dir, L.mom H.loops, H.lsq, H.extra⟩

/-- **[R.15a.3.p2.v75c]** The regulated coefficient [GE.E21a] of the transported term. -/
theorem ltCoeff_term {t : Term Γ} (ht : t.route = R) (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    ltCoeff (L.term t) dir h = ltCoeff t (L.dirOf dir) h := by
  have e1 : L.mom (fun k => (⟨0, 0, ((dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩ : LC)) =
      fun k => ⟨0, 0, ((L.dirOf dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩ := by
    funext k
    simp only [mom, lcZsmul, dirOf, mul_zero, smul_smul, Int.cast_mul]
  have e2 : L.mom (fun _ => (⟨0, 0, 0⟩ : LC)) = fun _ => ⟨0, 0, 0⟩ := by
    funext k
    simp only [mom, lcZsmul, mul_zero, smul_zero]
  simp only [ltCoeff, L.propMom_term ht, e1, e2]

variable {t : Term Γ} (ht : t.route = R) (H : HardSplit Γ)
include ht

/-- **[R.15a.3.p2.v75c]** The regulated coefficient at a vertex [GE.E21e] of the transported term. -/
theorem vtxLtCoeff_term (dir : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    vtxLtCoeff (L.term t) dir h = vtxLtCoeff t (L.dirOf dir) h := by
  have e1 : L.mom (fun k => (⟨0, 0, ((dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩ : LC)) =
      fun k => ⟨0, 0, ((L.dirOf dir k : ℤ) : ℝ) • EuclideanSpace.single 0 1⟩ := by
    funext k
    simp only [mom, lcZsmul, dirOf, mul_zero, smul_smul, Int.cast_mul]
  have e2 : L.mom (fun _ => (⟨0, 0, 0⟩ : LC)) = fun _ => ⟨0, 0, 0⟩ := by
    funext k
    simp only [mom, lcZsmul, mul_zero, smul_zero]
  simp only [vtxLtCoeff, L.vertexMom_term ht, e1, e2]

/-- **[R.15a.3.p2.v75d]** Slashed line momenta [GE.E21b] transport. -/
theorem momLine_term (h : Fin Γ.g.nH) (v : LC) :
    momLine (L.term t) H h v = momLine t (L.split H) h v := by
  simp only [momLine, L.ltCoeff_term ht, split]

/-- **[R.15a.3.p2.v75e]** Squared line momenta [GE.E21c] transport. -/
theorem sqD_term (h : Fin Γ.g.nH) : sqD (L.term t) H h = sqD t (L.split H) h := by
  simp only [sqD, L.ltCoeff_term ht, L.propMom_term ht, split]

/-- **[R.15a.3.p2.v75f]** Quark lines [GE.E22] transport. -/
theorem quarkLineD_term (η : ℝ) (h : Fin Γ.g.nH) :
    quarkLineD (L.term t) H η h = quarkLineD t (L.split H) η h := by
  simp only [quarkLineD, L.momLine_term ht, L.sqD_term ht, L.propMom_term ht]
  rfl

/-- **[R.15a.3.p2.v75g]** Gluon lines [GE.E23a] transport. -/
theorem gluonTermsD_term (η : ℝ) (h : Fin Γ.g.nH) :
    gluonTermsD (L.term t) H η h = gluonTermsD t (L.split H) η h := by
  simp only [gluonTermsD, L.momLine_term ht, L.sqD_term ht, L.propMom_term ht, vtxLine, vtxLineRev,
    L.vertexMom_term ht, L.vtxLtCoeff_term ht]
  rfl

/-- **[R.15a.3.p2.v75h]** Counterterm vertices transport. -/
theorem ctVertexLineD_term (pm : PhotonMode) (h : Fin Γ.g.nH) :
    ctVertexLineD (L.term t) H pm h = ctVertexLineD t (L.split H) pm h := by
  simp only [ctVertexLineD, L.momLine_term ht, L.vertexMom_term ht]
  rfl

/-- **[R.15a.3.p2.v75i]** Chain factors [GE.E24f] transport. -/
theorem chainElemsD_term (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    chainElemsD (L.term t) H η pm hs ch = chainElemsD t (L.split H) η pm hs ch := by
  cases hs with
  | nil => rfl
  | cons a l =>
    simp only [chainElemsD, L.quarkLineD_term ht, L.ctVertexLineD_term ht]
    rfl

/-- **[R.15a.3.p2.v75j]** The flat line of a chain [GE.E24d] transports. -/
theorem chainLineD_term (η : ℝ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    chainLineD (L.term t) H η pm hs ch = chainLineD t (L.split H) η pm hs ch := by
  simp only [chainLineD, L.chainElemsD_term ht]

/-- **[R.15a.3.p2.v75k]** The chain matrix [GE.E24l] transports. -/
theorem chainMatTD_term (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (μT : Fin Γ.g.nH → Fin 4) :
    chainMatTD (L.term t) H η d pm hs μT = chainMatTD t (L.split H) η d pm hs μT := by
  have h1 : chainLineD (L.term t) H η pm hs = chainLineD t (L.split H) η pm hs :=
    funext (L.chainLineD_term ht H η pm hs)
  simp only [chainMatTD, h1, L.gluonTermsD_term ht]
  rfl

/-- **[R.15a.3.p2.v75l]** The target factor [GE.E11] transports. -/
theorem targetFactor_term (σ : Assign Γ) (vT : Fin Γ.g.nV) :
    targetFactor (L.term t) σ H.loops vT = targetFactor t σ (L.split H).loops vT := by
  simp only [targetFactor, targetFactorOn, L.vertexMom_term ht]
  rfl

/-- **[R.15a.3.p2.v75m]** The target-line pre-integrand [GE.E26d] transports. -/
theorem preIntegrandPPT_term (η : ℝ) (d : ℂ) (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) :
    preIntegrandPPT (L.term t) H η d hs vT = preIntegrandPPT t (L.split H) η d hs vT := by
  have ht' : t.factorTerm.route = R := ht
  have h1 : pairHardMatD (L.term t.factorTerm) H = pairHardMatD t.factorTerm (L.split H) := by
    funext η d pm hs μT
    have h3 : tgtGluonKEntry (L.term t.factorTerm) H = tgtGluonKEntry t.factorTerm (L.split H) := by
      funext a b
      simp only [tgtGluonKEntry, L.vertexMom_term ht']
      rfl
    simp only [pairHardMatD, pairHardLineD, L.gluonTermsD_term ht', L.chainElemsD_term ht', h3]
    rfl
  have h2 : pairSpinFactor (L.term t) H.loops = pairSpinFactor t (L.split H).loops := by
    funext η sp p
    cases p <;> simp only [pairSpinFactor, quarkLineMat, L.propMom_term ht]
    rfl
  simp only [preIntegrandPPT, show (L.term t).factorTerm = L.term t.factorTerm from rfl, h1, h2,
    L.targetFactor_term ht]
  rfl

/-- **[R.15a.3.p2.v75n]** The nested pre-integrand [GE.E26e] transports. -/
theorem preIntegrandPPN_term (η : ℝ) (d : ℂ) (hs : List (Fin Γ.g.nH)) (vT : Fin Γ.g.nV) :
    preIntegrandPPN (L.term t) H η d hs vT = preIntegrandPPN t (L.split H) η d hs vT := by
  have ht' : t.factorTerm.route = R := ht
  have h1 : pairPieceLines (L.term t.factorTerm) H = pairPieceLines t.factorTerm (L.split H) := by
    funext η pm hs cs ch
    simp only [pairPieceLines, L.chainElemsD_term ht']
  simp only [preIntegrandPPN, show (L.term t).factorTerm = L.term t.factorTerm from rfl, h1,
    L.targetFactor_term ht, L.gluonTermsD_term ht']
  rfl

/-- **[R.15a.3.p2.v75o]** The pre-integrand with target-fed three-gluon vertices [GE.E26g]
transports. -/
theorem preIntegrandGD_term (η : ℝ) (d : ℂ) :
    preIntegrandGD (L.term t) H η d = preIntegrandGD t (L.split H) η d := by
  have ht' : t.factorTerm.route = R := ht
  have h1 : gggLorentzD (L.term t.factorTerm) H = gggLorentzD t.factorTerm (L.split H) := by
    funext v xs a b
    simp only [gggLorentzD, L.vertexMom_term ht']
    rfl
  have h2 : gggEntryD (L.term t.factorTerm) H = gggEntryD t.factorTerm (L.split H) := by
    funext ch e
    simp only [gggEntryD, h1]
  have h3 : chainMatGD (L.term t.factorTerm) H = chainMatGD t.factorTerm (L.split H) := by
    funext η d pm hs μT
    simp only [chainMatGD, h2, L.gluonTermsD_term ht', L.chainLineD_term ht']
    rfl
  simp only [preIntegrandGD, show (L.term t).factorTerm = L.term t.factorTerm from rfl, h3,
    L.targetFactor_term ht]
  rfl

/-- **[R.15a.3.p2.v75p]** The several-chain pre-integrand [GE.E26b] transports. -/
theorem preIntegrandMCD_term (η : ℝ) (d : ℂ) :
    preIntegrandMCD (L.term t) H η d = preIntegrandMCD t (L.split H) η d := by
  have ht' : t.factorTerm.route = R := ht
  have h1 : chainMatMD (L.term t.factorTerm) H = chainMatMD t.factorTerm (L.split H) := by
    funext η d pm hs μT ρ
    simp only [chainMatMD, L.gluonTermsD_term ht', L.chainLineD_term ht']
    rfl
  have h2 : multiChainAmpD (L.term t.factorTerm) H = multiChainAmpD t.factorTerm (L.split H) := by
    funext η d hss σ
    simp only [multiChainAmpD, h1]
    rfl
  have h3 : preIntegrandPPD (L.term t) H η d = preIntegrandPPD t (L.split H) η d := by
    simp only [preIntegrandPPD, L.preIntegrandPPT_term ht, L.preIntegrandPPN_term ht,
      L.preIntegrandGD_term ht]
    rfl
  simp only [preIntegrandMCD, show (L.term t).factorTerm = L.term t.factorTerm from rfl, h2, h3,
    L.targetFactor_term ht]
  rfl

/-- **[R.15a.3.p2.v75] The pre-integrand [GE.E26] of a DIS term transports** along a signed loop
relabelling, for any graph. -/
theorem preIntegrandD_term (hkin : t.kin.pdf = none) (η : ℝ) (d : ℂ) :
    preIntegrandD (L.term t) H η d = preIntegrandD t (L.split H) η d := by
  have ht' : t.factorTerm.route = R := ht
  have hk : (L.term t).kin.pdf.isSome = false := by
    rw [show (L.term t).kin.pdf = none from hkin]; rfl
  have hk' : t.kin.pdf.isSome = false := by rw [hkin]; rfl
  simp only [preIntegrandD, hk, hk', Bool.false_eq_true, ite_false, show (L.term t).factorTerm = L.term t.factorTerm from rfl,
    L.chainMatTD_term ht', L.targetFactor_term ht, L.preIntegrandMCD_term ht]
  rfl

end LoopFlip

end GE

end DISFact
