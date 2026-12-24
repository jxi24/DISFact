import DISFact.Assembly.UVCtCurrentLimit
import DISFact.Assembly.WitnessStruckCuts

/-!
# [R.15a.3.p3.s80]–[R.15a.3.p3.s87] Pre-integrand of the cut-line `ctQuark` graphs with the residue rules

The four graphs [P4.h10.a.d11] `ctStruck f left anti` and all their labellings are treated by one argument:
[R.15a.3.p3.s80] lists the facts about the quark line `h0, x1, x2, h3` that the evaluator reads.
The matrix of the residue term [GE.E27r] is `−Q_f²` times the photon matrix of the cut momentum.
-/

namespace DISFact.CtStruck

open DISFact.GE DISFact.CtGraphs

variable {nf : ℕ}

/-- **[R.15a.3.p3.s80] The quark line of a cut-line `ctQuark` graph.** `h0, x1, x2, h3` are the quark ends of the lines
target–current, current–`ctQuark`, `ctQuark`–current, current–target along the flow; `cl` is the end of the cut line on
the left of the cut; `left` is the side of the counterterm, `anti` the antiquark flow. -/
structure CtLine (Γ : CutGraph nf) (f : Fin nf) (left anti : Bool) (h0 x1 x2 h3 cl : Fin Γ.g.nH) : Prop where
  k0 : Γ.g.kind (Γ.g.vtx h0) = .target
  k1 : Γ.g.kind (Γ.g.vtx x1) = .current f
  k2 : Γ.g.kind (Γ.g.vtx x2) = .ctQuark f 1
  k3 : Γ.g.kind (Γ.g.vtx h3) = .current f
  k4 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h3)) = .target
  p0 : Γ.g.vtx (Γ.g.pair h0) = Γ.g.vtx x1
  p1 : Γ.g.vtx (Γ.g.pair x1) = Γ.g.vtx x2
  p2 : Γ.g.vtx (Γ.g.pair x2) = Γ.g.vtx h3
  s1 : Γ.side (Γ.g.vtx x1) = !anti
  s2 : Γ.side (Γ.g.vtx x2) = left
  s3 : Γ.side (Γ.g.vtx h3) = anti
  q1 : Γ.g.field x1 = .quark f
  q2 : Γ.g.field x2 = .quark f
  only : ∀ h, (match Γ.g.field h with | .quark _ => true | _ => false) = true → h = h0 ∨ h = x1 ∨ h = x2 ∨ h = h3
  noGluon : ∀ h, Γ.g.field h ≠ .gluon
  gPower : Γ.g.gPower = 2
  loops : Γ.g.loops = 1
  cut : cutReps (Γ := Γ) = [cl]
  chain : ∀ (k : Kin nf) (R : MomentumRouting Γ), k.pdf = none → openChain (Term.base k R) = some [h0, x1, x2, h3]
  closed : closedFermionLoops (Γ := Γ) = 0
  nV : Γ.g.nV = 4
  nH : Γ.g.nH = 8

/-- **[R.15a.3.p3.s81]** The residue rules [GE.E27r]: `cut` on the cut quark line, `prop` on the on-shell line. -/
def ctRes {Γ : CutGraph nf} (left anti : Bool) (x1 x2 : Fin Γ.g.nH) : Fin Γ.g.nH → Option (LineRes Γ) :=
  fun h => if h = (if left = anti then x1 else x2) then some .cut
    else if h = (if left = anti then x2 else x1) then some .prop else none

variable {Γ : CutGraph nf} {f : Fin nf} {left anti : Bool} {h0 x1 x2 h3 cl : Fin Γ.g.nH}

/-- **[R.15a.3.p3.s80a]** The two inner quark ends differ. -/
theorem CtLine.ne (S : CtLine Γ f left anti h0 x1 x2 h3 cl) : x1 ≠ x2 := by
  intro h
  have h1 := S.k1
  rw [h, S.k2] at h1
  cases h1

/-- **[R.15a.3.p3.s82a]** An end line of the chain, at the target, is the empty product. -/
theorem quarkLineD_target (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) (hins : ∀ h, t.ins h = 1)
    (ht : Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) :
    quarkLineD t H η h = fone := by
  rcases ht with ht | ht <;> simp [quarkLineD, hins, ht, matLine, fone, fmul]

/-- **[R.15a.3.p3.s82b]** The photon vertex on the chain. -/
theorem vertexLineD_current (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) (h : Fin Γ.g.nH) {b : Bool}
    (hk : Γ.g.kind (Γ.g.vtx h) = .current f) (hs : Γ.side (Γ.g.vtx h) = b) :
    vertexLineD t pm [] (Γ.g.vtx h) ++ ctVertexLineD t H pm h =
      [(Chain.sideConj b (Complex.I * (t.kin.charge f : ℂ)), match pm with
        | .metric => [Chain.Atom.idx Γ.g.nH]
        | .momenta => [Chain.Atom.vec (cvec t.kin.projectorP)])] := by
  cases pm <;> cases b <;> simp [vertexLineD, ctVertexLineD, hk, hs, Model.SM.lineRule, fsmul]

/-- **[R.15a.3.p3.s82c]** The `ctQuark` vertex on the chain. -/
theorem vertexLineD_ctQuark (t : Term Γ) (H : HardSplit Γ) (hH : H.dir = 0) (pm : PhotonMode) (h : Fin Γ.g.nH) {b : Bool}
    (hk : Γ.g.kind (Γ.g.vtx h) = .ctQuark f 1) (hs : Γ.side (Γ.g.vtx h) = b) (hg : ∀ h, Γ.g.field h ≠ .gluon) :
    vertexLineD t pm [] (Γ.g.vtx h) ++ ctVertexLineD t H pm h =
      [(Chain.sideConj b Complex.I, [Chain.Atom.vec (cvec (t.vertexMom h H.loops))]), (0, [Chain.Atom.lT])] := by
  have hl : ltCoeff t H.dir h = 0 := by simp [ltCoeff, hH]
  have hf : findField Γ (Γ.g.vtx h) .gluon 0 = none := by
    have : (hList Γ (Γ.g.vtx h)).filter (fun h => Γ.g.field h == .gluon) = [] := by
      simp [List.filter_eq_nil_iff, hg]
    simp [findField, this, hg]
  simp [vertexLineD, ctVertexLineD, hk, hs, hf, fsmul, momLine, hl]

/-- **[R.15a.3.p3.s82d]** The two inner lines with the residue rules [R.15a.3.p3.s81]. -/
theorem quarkLineD_ctRes (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (hins : ∀ h, t.ins h = 1) (hres : t.res = ctRes left anti x1 x2) :
    ∃ a b : ℂ, quarkLineD t H η x1 = [(a, [])] ∧ quarkLineD t H η x2 = [(b, [])] ∧
      a * b * Chain.sideConj left Complex.I = if anti then 1 else -1 := by
  have hn := S.ne
  have hn' := S.ne.symm
  refine ⟨if left = anti then (if anti then -1 else 1) else Chain.sideConj (!anti) Complex.I,
    if left = anti then Chain.sideConj left Complex.I else (if left then 1 else -1), ?_, ?_, ?_⟩
  · cases left <;> cases anti <;>
      simp [quarkLineD, hins, hres, ctRes, S.k1, S.p1, S.k2, S.s1, S.s2, Canon.isCut, matLine, fone, fmul, fsmul, hn]
  · cases left <;> cases anti <;>
      simp [quarkLineD, hins, hres, ctRes, S.k2, S.p2, S.k3, S.s2, S.s3, Canon.isCut, matLine, fone, fmul, fsmul, hn']
  · cases left <;> cases anti <;> simp

/-- **[R.15a.3.p3.s83] The chain of the residue term**: `−Q_f²` times the photon matrix of the cut momentum `p`, with and
without the target lines, for both flows and both sides of the counterterm. -/
theorem chainMat_ctRes (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ) (H : HardSplit Γ) (hH : H.dir = 0) (η : ℝ)
    (d : ℂ) (pm : PhotonMode) (hins : ∀ h, t.ins h = 1) (hres : t.res = ctRes left anti x1 x2) (p : LC)
    (hp : cvec (t.vertexMom x2 H.loops) = (if anti then (-1 : ℂ) else 1) • cvec p) (μT : Fin Γ.g.nH → Fin 4) :
    chainMatTD t H η d pm [h0, x1, x2, h3] μT =
        (-((t.kin.charge f : ℂ) ^ 2)) • photonChainMat d (cvec t.kin.projectorP) (cvec p) pm ∧
      pairHardMatD t H η d pm [h0, x1, x2, h3] μT =
        (-((t.kin.charge f : ℂ) ^ 2)) • photonChainMat d (cvec t.kin.projectorP) (cvec p) pm := by
  obtain ⟨a, b, ha, hb, hab⟩ := quarkLineD_ctRes S t H η hins hres
  have e0 := quarkLineD_target t H η h0 hins (.inl S.k0)
  have e3 := quarkLineD_target t H η h3 hins (.inr S.k4)
  have v1 := vertexLineD_current t H pm x1 S.k1 S.s1
  have v2 := vertexLineD_ctQuark t H hH pm x2 S.k2 S.s2 S.noGluon
  have v3 := vertexLineD_current t H pm h3 S.k3 S.s3
  have hi : innerGluonReps (Γ := Γ) = [] := by simp [innerGluonReps, gluonReps_eq_nil S.noGluon]
  have ht : tgtGluonReps (Γ := Γ) = [] := by simp [tgtGluonReps, gluonReps_eq_nil S.noGluon]
  set c : ℂ := Chain.sideConj anti (Complex.I * (t.kin.charge f : ℂ)) *
    (b * (Chain.sideConj left Complex.I * (a * Chain.sideConj (!anti) (Complex.I * (t.kin.charge f : ℂ))))) with hc
  have hcv : c * (if anti then (-1 : ℂ) else 1) = -((t.kin.charge f : ℂ) ^ 2) := by
    have h1 : c = a * b * Chain.sideConj left Complex.I * ((t.kin.charge f : ℂ) ^ 2) := by
      rw [hc]
      cases anti <;> simp <;> linear_combination (-(a * b * Chain.sideConj left Complex.I * (t.kin.charge f : ℂ) ^ 2)) * Complex.I_sq
    rw [h1, hab]
    cases anti <;> simp
  have km : flatMatD H d [(c, [Chain.Atom.idx Γ.g.nH, .vec (cvec (t.vertexMom x2 H.loops)), .idx Γ.g.nH]),
      (0, [.idx Γ.g.nH, .lT, .idx Γ.g.nH])] =
      (-((t.kin.charge f : ℂ) ^ 2)) • photonChainMat d (cvec t.kin.projectorP) (cvec p) .metric := by
    rw [← hcv, hp, flatMatD_metric_lT, photonChainMat, map_smul, smul_smul, smul_smul]
    exact congrArg (· • _) (by ring)
  have kP : flatMatD H d [(c, [Chain.Atom.vec (cvec t.kin.projectorP), .vec (cvec (t.vertexMom x2 H.loops)),
      .vec (cvec t.kin.projectorP)]), (0, [.vec (cvec t.kin.projectorP), .lT, .vec (cvec t.kin.projectorP)])] =
      (-((t.kin.charge f : ℂ) ^ 2)) • photonChainMat d (cvec t.kin.projectorP) (cvec p) .momenta := by
    rw [← hcv, hp, flatMatD_momenta_lT, photonChainMat, map_smul, mul_smul_comm, smul_mul_assoc, smul_smul]
  have hE : ∀ pm', pm = pm' → chainElemsD t H η pm' [h0, x1, x2, h3] [] =
      [fone, vertexLineD t pm' [] (Γ.g.vtx h3) ++ ctVertexLineD t H pm' h3, [(b, [])],
        vertexLineD t pm' [] (Γ.g.vtx x2) ++ ctVertexLineD t H pm' x2, [(a, [])],
        vertexLineD t pm' [] (Γ.g.vtx x1) ++ ctVertexLineD t H pm' x1, fone] := by
    rintro _ rfl
    rw [← e3, ← ha, ← hb]
    nth_rw 2 [e3]
    rw [← e0]
    rfl
  constructor
  · unfold chainMatTD
    rw [hi, ht]
    cases pm
    · refine (congrArg (flatMatD H d) ?_).trans km
      simp only [chainLineD, List.map_nil, List.sections, List.append_nil, List.flatMap_cons, List.flatMap_nil, hE _ rfl, v1, v2, v3]
      simp [fone, fmul, fsmul, hc]
    · refine (congrArg (flatMatD H d) ?_).trans kP
      simp only [chainLineD, List.map_nil, List.sections, List.append_nil, List.flatMap_cons, List.flatMap_nil, hE _ rfl, v1, v2, v3]
      simp [fone, fmul, fsmul, hc]
  · unfold pairHardMatD
    rw [hi, ht]
    cases pm
    · refine (congrArg (flatMatD H d) ?_).trans km
      simp only [pairHardLineD, List.map_nil, List.sections, List.append_nil, List.flatMap_cons, List.flatMap_nil, hE _ rfl, v1, v2, v3]
      simp [fone, fmul, fsmul, hc]
    · refine (congrArg (flatMatD H d) ?_).trans kP
      simp only [pairHardLineD, List.map_nil, List.sections, List.append_nil, List.flatMap_cons, List.flatMap_nil, hE _ rfl, v1, v2, v3]
      simp [fone, fmul, fsmul, hc]

/-- **[R.15a.3.p3.s84a]** The two photon modes of [R.15a.3.p3.s83] together: `−Q_f²` times the projected Born matrix. -/
theorem photonSum_ctRes (K : Kin nf) (d c : ℂ) (p : LC) {A B : Matrix (Fin 4) (Fin 4) ℂ}
    (hA : A = c • photonChainMat d (cvec K.projectorP) (cvec p) .metric)
    (hB : B = c • photonChainMat d (cvec K.projectorP) (cvec p) .momenta) :
    (-(photonSplit d K.projectorP K.q K.Q K.i).1) • A + (photonSplit d K.projectorP K.q K.Q K.i).2 • B =
      c • handbagMat K d p := by
  rw [hA, hB, handbagMat, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm c, mul_comm c]

/-- **[R.15a.3.p3.s84b]** The search for the target vertex. -/
theorem find_target {vT : Fin Γ.g.nV} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT) :
    ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
  find?_eq_some_of_unique (List.mem_finRange _) (by simp [(ht vT).2 rfl]) (fun v _ hv => (ht v).1 (by simpa using hv))

/-- **[R.15a.3.p3.s84] Pre-integrand of the residue term without projection** [GE.E26]. -/
theorem preIntegrandD_ctRes (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ) (H : HardSplit Γ) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) (hins : ∀ h, t.ins h = 1) (hres : t.res = ctRes left anti x1 x2) (p : LC)
    (hp : cvec (t.factorTerm.vertexMom x2 H.loops) = (if anti then (-1 : ℂ) else 1) • cvec p)
    (hpp : t.pairProj = []) (hpdf : t.kin.pdf = none) {vT : Fin Γ.g.nV} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
          ((-((t.kin.charge f : ℂ) ^ 2)) • handbagMat t.factorTerm.kin d p)
            (spin4 (Γ.g.field (Γ.g.pair h3)) (σ (Γ.g.pair h3)).1) (spin4 (Γ.g.field h0) (σ h0).1) := by
  have hc : openChain t = some [h0, x1, x2, h3] :=
    (openChain_congr t (Term.base t.kin t.route) hpp rfl).trans (S.chain _ _ hpdf)
  have hl : ([h0, x1, x2, h3] : List (Fin Γ.g.nH)).getLast? = some h3 := rfl
  have hM := fun pm μT => (chainMat_ctRes S t.factorTerm H hH η d pm hins hres p hp μT).1
  unfold preIntegrandD
  rw [hc, find_target ht, ite_eq_right (by simp [hpdf])]
  simp only [List.head?_cons, hl, S.closed, pow_zero, mul_one, S.nV, S.nH]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  exact congrFun (congrFun (photonSum_ctRes t.factorTerm.kin d _ p (hM _ _) (hM _ _)) _) _

/-- **[R.15a.3.p3.s85] Pre-integrand of the projected residue term** [GE.E26d]: the trace with `γ⁻/2` times `γ⁺/2`. -/
theorem preIntegrandD_ctRes_target (S : CtLine Γ f left anti h0 x1 x2 h3 cl) (t : Term Γ) (H : HardSplit Γ)
    (hH : H.dir = 0) (η : ℝ) (d : ℂ) (hins : ∀ h, t.ins h = 1) (hres : t.res = ctRes left anti x1 x2) (p : LC)
    (hp : cvec (t.factorTerm.vertexMom x2 H.loops) = (if anti then (-1 : ℂ) else 1) • cvec p)
    {P : PairProj Γ} (hpp : t.pairProj = [P]) (hfl : pairFlow P = .quark h0 (Γ.g.pair h3))
    (hon : pairOnTargets [h0, x1, x2, h3] [P] = true)
    (hpdf : t.kin.pdf = none) {vT : Fin Γ.g.nV} (ht : ∀ v, Γ.g.kind v = .target ↔ v = vT) :
    preIntegrandD t H η d = 1 / ((Nat.factorial 4 : ℂ) * (Nat.factorial 8 : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t.factorTerm σ * targetFactor t σ H.loops vT *
          (projTr ((-((t.kin.charge f : ℂ) ^ 2)) • handbagMat t.factorTerm.kin d p) •
            ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩)))
            (spin4 (Γ.g.field (Γ.g.pair h3)) (σ (Γ.g.pair h3)).1) (spin4 (Γ.g.field h0) (σ h0).1) := by
  have hc : openChain { t with pairProj := [] } = some [h0, x1, x2, h3] :=
    (openChain_congr _ (Term.base t.kin t.route) rfl rfl).trans (S.chain _ _ hpdf)
  have hpc : pairChain t = some [h0, x1, x2, h3] := by
    simp only [pairChain, hpp, hc, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hon, Bool.true_or]
  have hl : ([h0, x1, x2, h3] : List (Fin Γ.g.nH)).getLast? = some h3 := rfl
  have hM := fun pm μT => (chainMat_ctRes S t.factorTerm H hH η d pm hins hres p hp μT).2
  have kp : Γ.g.kind (Γ.g.vtx (Γ.g.pair h0)) = .current f := by rw [S.p0, S.k1]
  have n1 : h3 ≠ Γ.g.pair h0 := fun e => by
    have h1 := S.s3
    rw [e, S.p0, S.s1] at h1
    cases anti <;> cases h1
  have n2 : Γ.g.pair h3 ≠ h3 := fun e => by have h1 := S.k4; rw [e, S.k3] at h1; cases h1
  have n3 : Γ.g.pair h3 ≠ Γ.g.pair h0 := fun e => by have h1 := S.k4; rw [e, kp] at h1; cases h1
  have n4 : h0 ≠ h3 := fun e => by have h1 := S.k0; rw [e, S.k3] at h1; cases h1
  have n5 : h0 ≠ Γ.g.pair h0 := fun e => by have h1 := S.k0; rw [e, kp] at h1; cases h1
  have q3 : quarkLineMat t H.loops η h3 = 1 := by simp [quarkLineMat, S.k4, hins]
  have q0 : quarkLineMat t H.loops η h0 = 1 := by simp [quarkLineMat, S.k0, hins]
  have hS : ∀ (μT : Fin Γ.g.nH → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ),
      ∑ u : Fin 4, ∑ v : Fin 4, M u v * pairSpinFactor t H.loops η
        (Function.update (Function.update μT h3 u) (Γ.g.pair h0) v) (pairFlow P) =
      (projTr M • ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) (μT (Γ.g.pair h3)) (μT h0) := fun μT M => by
    have hs := sum_pairSpinFactor_update t H.loops η μT M h0 (Γ.g.pair h3)
      (by rwa [Γ.g.pair_invol]) (by rwa [Γ.g.pair_invol]) n3 (by rwa [Γ.g.pair_invol]) n5
    rw [Γ.g.pair_invol, q3, q0, one_mul, mul_one, ← projTr_eq_trace] at hs
    rw [hfl]
    exact hs
  rw [preIntegrandD_eq_PPD t hpdf (by simp [hpp]),
    preIntegrandPPD_of_pairOnTargets _ _ _ hpc (find_target ht) (hpp ▸ hon) H η d]
  unfold preIntegrandPPT
  simp only [hpp, List.head?_cons, hl, S.closed, pow_zero, mul_one, S.nV, S.nH, hS]
  refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _ ?_)
  exact congrArg (fun M => (projTr M • ((1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩))) _ _)
    (photonSum_ctRes t.factorTerm.kin d _ p (hM _ _) (hM _ _))

end DISFact.CtStruck
