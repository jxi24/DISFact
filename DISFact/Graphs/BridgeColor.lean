import DISFact.Graphs.LowOrderBubbleColor

/-!
# The `d = 4` bridge, layer (b2): colour × spin split of [GE.E13] ([R.15c.1], B61)

Every vertex factor [GE.E9] of a vertex without a bosonic rule (no `ggg`, `gggg`, ghost vertex)
and every line factor [GE.E10] is a Dirac/Lorentz part times the colour part of [GE.E25]
([R.15c.1.h137], [R.15c.1.h139]). Summing the internal spin labels first, the four-dimensional
pre-integrand [GE.E13] of a DIS term without pair projections is the sum over colour assignments
and target spins (`tgtSpinOnly`, [GE.E25a]) of `colorFactorD × targetFactor × diracSum`
([R.15c.1.h142]), the shape of [GE.E26]. The `d = 4` bridge `hb` of [R.15c.1.h116] then reduces to
the per-assignment Dirac identity `diracSum = M[row, column]` ([R.15c.1.h143]), layers (b3)–(b4).
-/

namespace DISFact

open Finset

variable {nf : ℕ}

namespace GE

variable {Γ : CutGraph nf}

/-- **[R.15c.1.h134] Zero spin label** of a species: `0 : Fin 4` for quarks, antiquarks and
gluons, `()` otherwise; the label `spin4` sends to `0`. -/
def spin0 : (f : FieldKind nf) → f.spinIdx
  | .quark _ => (0 : Fin 4)
  | .antiquark _ => (0 : Fin 4)
  | .gluon => (0 : Fin 4)
  | .ghost => ()
  | .antighost => ()
  | .eikonal => ()

/-- **[R.15c.1.h134]** `spin4` vanishes exactly at the zero label. -/
theorem spin4_eq_zero_iff (f : FieldKind nf) (s : f.spinIdx) : spin4 f s = 0 ↔ s = spin0 f := by
  cases f <;> first | exact Iff.rfl | exact ⟨fun _ => rfl, fun _ => rfl⟩

/-- **[R.15c.1.h134]** -/
theorem spin4_spin0 (f : FieldKind nf) : spin4 f (spin0 f) = 0 :=
  (spin4_eq_zero_iff f _).2 rfl

/-- **[R.15c.1.h135] Projection onto target-spin assignments:** the spin labels off the target's
half-edges are set to the zero label, colours and the target's labels are kept. -/
def tgtProj (σ : Assign Γ) : Assign Γ := fun h =>
  if Γ.g.kind (Γ.g.vtx h) = .target then σ h else (spin0 (Γ.g.field h), (σ h).2)

/-- **[R.15c.1.h135]** -/
@[simp] theorem tgtProj_snd (σ : Assign Γ) (h : Fin Γ.g.nH) : (tgtProj σ h).2 = (σ h).2 := by
  unfold tgtProj; split_ifs <;> rfl

/-- **[R.15c.1.h135]** -/
theorem tgtProj_of_target (σ : Assign Γ) {h : Fin Γ.g.nH}
    (hh : Γ.g.kind (Γ.g.vtx h) = .target) : tgtProj σ h = σ h := by
  simp [tgtProj, hh]

/-- **[R.15c.1.h135]** The projection lands in the target-spin assignments [GE.E25a]. -/
theorem tgtSpinOnly_tgtProj (σ : Assign Γ) : tgtSpinOnly (tgtProj σ) := by
  intro h hh
  simp only [tgtProj, hh, ↓reduceIte]
  exact spin4_spin0 _

/-- **[R.15c.1.h135]** and is the identity on them. -/
theorem tgtProj_eq_self {σ : Assign Γ} (hσ : tgtSpinOnly σ) : tgtProj σ = σ := by
  funext h
  by_cases hh : Γ.g.kind (Γ.g.vtx h) = .target
  · exact tgtProj_of_target σ hh
  · simp only [tgtProj, hh, ↓reduceIte]
    exact Prod.ext ((spin4_eq_zero_iff _ _).1 (hσ h hh)).symm rfl

/-- **[R.15c.1.h136]** The colour factor [GE.E25] reads the colour labels only. -/
theorem colorFactorD_congr (t : Term Γ) {σ σ' : Assign Γ} (hc : ∀ k, (σ' k).2 = (σ k).2) :
    colorFactorD t σ' = colorFactorD t σ := by
  unfold colorFactorD
  simp only [hc]

/-- **[R.15c.1.h136]** -/
theorem colorFactorD_tgtProj (t : Term Γ) (σ : Assign Γ) :
    colorFactorD t (tgtProj σ) = colorFactorD t σ :=
  colorFactorD_congr t (tgtProj_snd σ)

/-- **[R.15c.1.h136]** The target factor [GE.E11] reads the target's labels only. -/
theorem targetFactor_tgtProj (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) {vT : Fin Γ.g.nV}
    (hvT : Γ.g.kind vT = .target) :
    targetFactor t (tgtProj σ) ℓ vT = targetFactor t σ ℓ vT := by
  unfold targetFactor
  apply targetFactorOn_congr
  intro k hk
  have hmem : k ∈ hList Γ vT := by
    dsimp only [targetFactorEdges] at hk
    split_ifs at hk
    · rcases List.mem_append.1 hk with h | h <;> exact List.mem_of_mem_filter h
    · exact hk
  have hv : Γ.g.vtx k = vT := by
    simpa [hList] using hmem
  exact tgtProj_of_target σ (by rw [hv, hvT])

/-- **[R.15c.1.h137] Dirac/Lorentz part of a vertex factor** [GE.E9]: the vertex factor with
the colour matrix dropped (`1` at the target and at a PDF operator vertex). -/
noncomputable def vertexDirac (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    (v : Fin Γ.g.nV) : ℂ :=
  if Γ.g.kind v = .target then 1 else
  if isPdfOp v then 1
  else if Γ.g.kind v = .eikonalG then
    match findField Γ v .eikonal 0, findField Γ v .eikonal 1, findField Γ v .gluon 0 with
    | some _, some _, some hg =>
      Model.SM.eikonalVertex DiracModel4.g (Γ.side v) (4 * Real.pi) (cvec wilsonDir)
          (Chain.basisSlot (spin4 (Γ.g.field hg) (σ hg).1))
    | _, _, _ => 0
  else
  match Model.SM.slotKinds (Γ.g.kind v) with
  | none => 0
  | some l =>
    let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v l
    let x : ℕ → (Fin 4 → ℂ) := fun i => match he i with
      | some h => Chain.basisSlot (spin4 (Γ.g.field h) (σ h).1)
      | none => 0
    let p : ℕ → (Fin 4 → ℂ) := fun i => match he i with
      | some h => cvec (t.vertexMom h ℓ)
      | none => 0
    let xγ : Fin 4 → ℂ := Chain.basisSlot (if Γ.side v then ρL else ρR)
    let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
    match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v) x p xγ with
    | some (e, _) =>
      match he 1, he 0 with
      | some hOut, some hIn =>
        (e.toWord.eval D4) (spin4 (Γ.g.field hOut) (σ hOut).1) (spin4 (Γ.g.field hIn) (σ hIn).1)
      | _, _ => 0
    | none => 0

/-- **[R.15c.1.h137] Colour part of a vertex factor:** the vertex factor of the colour factor
[GE.E25]. -/
noncomputable def vertexColor (t : Term Γ) (σ : Assign Γ) (v : Fin Γ.g.nV) : ℂ :=
  let th : QCDTheory := ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
  let zero : ℕ → (Fin 4 → ℂ) := fun _ => 0
  if Γ.g.kind v = .target then 1 else
    if isPdfOp v then
      match findField Γ v .eikonal 0,
        ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with
      | some e, some hp =>
        if col3 (Γ.g.field e) (σ e).2 = col3 (Γ.g.field hp) (σ hp).2 then 1 else 0
      | _, _ => 0
    else if Γ.g.kind v = .eikonalG then
      match findField Γ v .eikonal 0, findField Γ v .eikonal 1, findField Γ v .gluon 0 with
      | some e1, some e2, some hg =>
        let eInf := if eikNear e1 then e1 else e2
        let eOp := if eikNear e1 then e2 else e1
        Model.SM.eikonalColor (adjOf (Γ.g.field hg) (σ hg).2)
          (col3 (Γ.g.field eInf) (σ eInf).2) (col3 (Γ.g.field eOp) (σ eOp).2)
      | _, _, _ => 0
    else
    match Model.SM.slotKinds (Γ.g.kind v) with
    | none => 0
    | some l =>
      let he : ℕ → Option (Fin Γ.g.nH) := slotHE Γ v l
      let a : ℕ → Model.SM.Adj := fun i => match he i with
        | some h => adjOf (Γ.g.field h) (σ h).2
        | none => 0
      match Model.SM.lineRule (V := Fin 4 → ℂ) th (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v)
          zero zero 0, he 1, he 0 with
      | some (_, colF), some hOut, some hIn =>
        colF a (col3 (Γ.g.field hOut) (σ hOut).2) (col3 (Γ.g.field hIn) (σ hIn).2)
      | _, _, _ => 0

/-- **[R.15c.1.h138] Colour part of a line factor:** the line `δ` of the colour factor
[GE.E25]. -/
def lineColor (σ : Assign Γ) (h : Fin Γ.g.nH) : ℂ :=
  match Γ.g.field h with
  | .quark _ | .antiquark _ =>
    if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
    else 0
  | .gluon | .ghost | .antighost =>
    if adjOf (Γ.g.field h) (σ h).2 = adjOf (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
    else 0
  | .eikonal =>
    if col3 (Γ.g.field h) (σ h).2 = col3 (Γ.g.field (Γ.g.pair h)) (σ (Γ.g.pair h)).2 then 1
    else 0

/-- **[R.15c.1.h138]** [GE.E25] is the product of the vertex and line colour parts. -/
theorem colorFactorD_eq_vertexLine (t : Term Γ) (σ : Assign Γ) :
    colorFactorD t σ = (∏ v, vertexColor t σ v) *
      ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineColor σ h :=
  rfl

/-- **[R.15c.1.h139] The line colour `δ` is already in the line factor:** multiplying the line
factor [GE.E10] by its colour part [R.15c.1.h138] changes nothing (the colour part is `1` or `0`,
and the line factor vanishes when its ends carry different labels). -/
theorem lineFactor_mul_lineColor (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ)
    (h : Fin Γ.g.nH) : lineFactor t σ ℓ η h * lineColor σ h = lineFactor t σ ℓ η h := by
  unfold lineColor
  split
  · rename_i f hf
    split_ifs with hc
    · rw [mul_one]
    · rw [mul_zero, lineFactor_eq_zero_of_col t σ ℓ η (by simp [hf, FieldKind.quarkLike]) hc]
  · rename_i f hf
    split_ifs with hc
    · rw [mul_one]
    · rw [mul_zero, lineFactor_eq_zero_of_col t σ ℓ η (by simp [hf, FieldKind.quarkLike]) hc]
  all_goals
    rename_i hf
    split_ifs with hc
    · rw [mul_one]
    · rw [mul_zero]
      unfold lineFactor
      simp only [hf]
      first
      | (rw [if_neg hc]; simp)
      | (dsimp only; rw [if_neg hc]; simp)

/-- **[R.15c.1.h140]** The colour matrix of a fermion-line rule does not depend on the slots. -/
theorem lineRule_eq_some_of {th : QCDTheory} {G ee : ℝ} {ct : ℂ} {left : Bool}
    {k : VertexKind th.nf} {x p : ℕ → (Fin 4 → ℂ)} {xγ : Fin 4 → ℂ}
    {e : Chain.LineElem (Fin 4 → ℂ)} {colF : (ℕ → Model.SM.Adj) → Matrix (Fin 3) (Fin 3) ℂ}
    (h : Model.SM.lineRule th G ee ct left k x p xγ = some (e, colF))
    (x' p' : ℕ → (Fin 4 → ℂ)) (xγ' : Fin 4 → ℂ) :
    ∃ e', Model.SM.lineRule th G ee ct left k x' p' xγ' = some (e', colF) := by
  cases k <;> simp only [Model.SM.lineRule, reduceCtorEq, Option.some.injEq, Prod.mk.injEq] at h ⊢
  all_goals exact ⟨_, rfl, h.2⟩

/-- **[R.15c.1.h140]** A vertex kind with slots and no bosonic rule has a fermion-line rule. -/
theorem lineRule_ne_none {th : QCDTheory} {G ee : ℝ} {ct : ℂ} {left : Bool}
    {k : VertexKind th.nf} {l : List (FieldKind th.nf)} (hsk : Model.SM.slotKinds k = some l)
    (hk : k ≠ .ggg ∧ k ≠ .gggg ∧ k ≠ .ghost) (x p : ℕ → (Fin 4 → ℂ)) (xγ : Fin 4 → ℂ) :
    Model.SM.lineRule th G ee ct left k x p xγ ≠ none := by
  cases k <;> simp_all [Model.SM.slotKinds, Model.SM.lineRule]

/-- **[R.15c.1.h141] Vertex factors split** into Dirac/Lorentz and colour parts at a vertex without
a bosonic rule. -/
theorem vertexFactor_eq_mul (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    (v : Fin Γ.g.nV) (hk : Γ.g.kind v ≠ .ggg ∧ Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost) :
    vertexFactor t σ ℓ ρL ρR v = vertexDirac t σ ℓ ρL ρR v * vertexColor t σ v := by
  unfold vertexFactor vertexDirac vertexColor
  dsimp only
  by_cases h1 : Γ.g.kind v = .target
  · simp only [h1, ↓reduceIte, mul_one]
  simp only [h1, ↓reduceIte]
  by_cases h2 : isPdfOp v = true
  · simp only [h2, ↓reduceIte, one_mul]
    rfl
  simp only [h2, ↓reduceIte, Bool.false_eq_true]
  by_cases h3 : Γ.g.kind v = .eikonalG
  · simp only [h3, ↓reduceIte]
    cases findField Γ v .eikonal 0 <;> cases findField Γ v .eikonal 1 <;>
      cases findField Γ v .gluon 0 <;> simp
  simp only [h3, ↓reduceIte]
  rcases hsk : Model.SM.slotKinds (Γ.g.kind v) with _ | l
  · simp
  · dsimp only
    cases hkv : Γ.g.kind v <;> simp only [hkv, Model.SM.slotKinds, reduceCtorEq, ne_eq,
        not_true_eq_false, and_false, false_and] at hsk hk h1 h3 <;>
      simp only [Model.SM.lineRule] <;>
      cases slotHE Γ v l 1 <;> cases slotHE Γ v l 0 <;> simp <;> rfl

/-- **[R.15c.1.h142] Dirac/Lorentz body** of [GE.E13] at an assignment: the Dirac/Lorentz parts of
the vertex factors [R.15c.1.h137] times the line factors [GE.E10] (whose colour `δ`s are `1` on
the assignments that matter, [R.15c.1.h139]). -/
noncomputable def diracBody (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) :
    ℂ :=
  (∏ v, vertexDirac t σ ℓ ρL ρR v) *
    ∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineFactor t σ ℓ η h

/-- **[R.15c.1.h142] Dirac sum** at a target-spin assignment `σ`: the photon-weighted sum
[GE.E7] of the Dirac/Lorentz bodies over the assignments projecting to `σ` (the internal spin
labels summed). The `d = 4` bridge asks that this be the chain-matrix entry of [GE.E26]. -/
noncomputable def diracSum (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (η : ℝ) : ℂ :=
  ∑ ρL : Fin 4, ∑ ρR : Fin 4, photonWeight 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i ρL ρR *
    ∑ σ' ∈ Finset.univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBody t σ' ℓ η ρL ρR

/-- **[R.15c.1.h142] Colour × spin split of [GE.E13]** (layer (b2) of the `d = 4` bridge): for a
DIS term without pair projections and without bosonic vertices, the four-dimensional
pre-integrand is the sum over the target-spin assignments [GE.E25a] of
`colorFactorD × targetFactor × diracSum`, as in [GE.E26]. -/
theorem preIntegrand_eq_colorSplit (t : Term Γ) (hpdf : t.kin.pdf = none)
    (hpp : t.pairProj = [])
    (hk : ∀ v, Γ.g.kind v ≠ .ggg ∧ Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost) {vT : Fin Γ.g.nV}
    (hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    (ℓ : FullLoop Γ) (η : ℝ) :
    preIntegrand t ℓ η =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) *
        ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
          colorFactorD t.factorTerm σ * targetFactor t.factorTerm σ ℓ vT * diracSum t.factorTerm σ ℓ η := by
  unfold preIntegrand
  have hpdf' : t.factorTerm.kin.pdf = none := hpdf
  have hpp' : t.factorTerm.pairProj = [] := hpp
  generalize t.factorTerm = t' at hpdf' hpp' ⊢
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hvT
  have hfilt : Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h ∧ h ∉ pairEdges t') =
      Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h) := by
    simp [pairEdges, hpp']
  have hbody : ∀ ρL ρR σ, (∏ v, vertexFactor t' σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineFactor t' σ ℓ η h) *
      targetFactor t' σ ℓ vT =
      colorFactorD t' (tgtProj σ) * targetFactor t' (tgtProj σ) ℓ vT * diracBody t' σ ℓ η ρL ρR := by
    intro ρL ρR σ
    rw [colorFactorD_tgtProj, targetFactor_tgtProj t' σ ℓ hT, colorFactorD_eq_vertexLine, diracBody,
      Finset.prod_congr rfl (fun v _ => vertexFactor_eq_mul t' σ ℓ ρL ρR v (hk v)),
      Finset.prod_mul_distrib]
    conv_lhs => rw [← Finset.prod_congr rfl (fun h _ => lineFactor_mul_lineColor t' σ ℓ η h),
      Finset.prod_mul_distrib]
    ring
  have hfib : ∀ ρL ρR, ∑ σ : Assign Γ, (∏ v, vertexFactor t' σ ℓ ρL ρR v) *
      (∏ h ∈ Finset.univ.filter (fun h : Fin Γ.g.nH => h < Γ.g.pair h), lineFactor t' σ ℓ η h) *
      targetFactor t' σ ℓ vT =
      ∑ τ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
        colorFactorD t' τ * targetFactor t' τ ℓ vT *
          ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtProj σ = τ), diracBody t' σ ℓ η ρL ρR := by
    intro ρL ρR
    rw [Finset.sum_congr rfl (fun σ _ => hbody ρL ρR σ),
      ← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ)) (g := tgtProj)
        (fun σ _ => by simpa using tgtSpinOnly_tgtProj σ)]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ hσ => ?_
    rw [(Finset.mem_filter.1 hσ).2]
  simp only [hpdf', hvT, hpp', List.map_nil, List.prod_nil, mul_one, hfilt]
  congr 1
  simp only [hfib, diracSum, Finset.mul_sum]
  conv_lhs => enter [2, ρL]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun ρL _ =>
    Finset.sum_congr rfl fun ρR _ => Finset.sum_congr rfl fun σ _ => ?_
  ring

/-- **[R.15c.1.h143]** In the scope of [GE.E24] (one open chain): no pair projections, and every
vertex is the target or a `qqg`/`current` vertex or one of their counterterms (no bosonic rule). -/
theorem openChain_spec {t : Term Γ} {hs : List (Fin Γ.g.nH)} (hoc : openChain t = some hs) :
    t.pairProj = [] ∧ ∀ v, Γ.g.kind v ≠ .ggg ∧ Γ.g.kind v ≠ .gggg ∧ Γ.g.kind v ≠ .ghost := by
  unfold openChain at hoc
  split at hoc
  · exact absurd hoc (by simp)
  split at hoc
  · exact absurd hoc (by simp)
  dsimp only at hoc
  split_ifs at hoc with hc
  simp only [Bool.and_eq_true] at hc
  refine ⟨List.isEmpty_iff.1 hc.1.1.1.2, fun v => ?_⟩
  have hv := List.all_eq_true.1 hc.2 v (List.mem_finRange v)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hv
  rcases hv with h | ⟨_, h⟩
  · simp [h]
  · refine ⟨?_, ?_, ?_⟩ <;> intro he <;> simp [he] at h

/-- **[R.15c.1.h143] The `d = 4` bridge from the Dirac identity** (single-chain DIS terms): if at
every target-spin assignment with non-zero colour factor the Dirac sum [R.15c.1.h142] is the
entry of the `d = 4` chain matrix of [GE.E26] (layers (b3)–(b4)), then the hypothesis `hb` of
[R.15c.1.h116] holds. -/
theorem preIntegrandD_four_eq_of_dirac (t : Term Γ) (hpdf : t.kin.pdf = none)
    {hs : List (Fin Γ.g.nH)} (hoc : openChain t = some hs) {vT : Fin Γ.g.nV}
    (hvT : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT)
    {h0 hk : Fin Γ.g.nH} (hh0 : hs.head? = some h0) (hhk : hs.getLast? = some hk)
    (L : FullLoop Γ) (η : ℝ)
    (hD : ∀ σ : Assign Γ, tgtSpinOnly σ → colorFactorD t.factorTerm σ ≠ 0 →
      diracSum t.factorTerm σ L η =
        ((-(photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
            chainMatTD t.factorTerm ⟨0, L, 0, true⟩ η 4 .metric hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) +
          (photonSplit 4 t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
            chainMatTD t.factorTerm ⟨0, L, 0, true⟩ η 4 .momenta hs
              (fun h => spin4 (Γ.g.field h) (σ h).1))
          (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1)
          (spin4 (Γ.g.field h0) (σ h0).1)) :
    preIntegrandD t ⟨0, L, 0, true⟩ η 4 = preIntegrand t L η := by
  obtain ⟨hpp, hkind⟩ := openChain_spec hoc
  rw [preIntegrand_eq_colorSplit t hpdf hpp hkind hvT L η]
  let t' := t.factorTerm
  have hsum : ∀ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ),
      colorFactorD t' σ * targetFactor t' σ L vT * diracSum t' σ L η =
      colorFactorD t' σ * targetFactor t' σ L vT *
        ((-(photonSplit 4 t'.kin.projectorP t'.kin.q t'.kin.Q t'.kin.i).1) •
            chainMatTD t' ⟨0, L, 0, true⟩ η 4 .metric hs
              (fun h => spin4 (Γ.g.field h) (σ h).1) +
          (photonSplit 4 t'.kin.projectorP t'.kin.q t'.kin.Q t'.kin.i).2 •
            chainMatTD t' ⟨0, L, 0, true⟩ η 4 .momenta hs
              (fun h => spin4 (Γ.g.field h) (σ h).1))
          (spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1)
          (spin4 (Γ.g.field h0) (σ h0).1) := by
    intro σ hσ
    by_cases hc : colorFactorD t' σ = 0
    · simp [hc]
    · rw [hD σ (Finset.mem_filter.1 hσ).2 hc]
  rw [Finset.sum_congr rfl hsum]
  unfold preIntegrandD
  simp only [hpdf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hoc, hvT, hh0, hhk] <;> rfl

end GE

end DISFact
