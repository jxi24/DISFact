import DISFact.Assembly.OrderTwoAntiLadder
import DISFact.Assembly.OrderTwoAntiRevFlat
import DISFact.Assembly.UVCatEarsSplitR2Label
import DISFact.Graphs.BridgeColor

/-!
# [P4.h13.anti.v] Charge conjugation of the pre-integrand

For a graph with one open quark chain, the pre-integrand [GE.E26] on the reversed graph [P4.h13.a1] with the target `T` is the one on the graph
with the target `C T C`. The chain is read backwards: every vertex and every cut line gives `-1`, the uncut lines none, because their momentum is
reversed too. The remaining sign of `M ↦ -C Mᵀ C` is the one of the target amplitude [R.15a.3.p2.v142].
-/

namespace DISFact.GE

open Chain DiracModel4 _root_.DISFact.RevWord _root_.DISFact.RegionReal _root_.DISFact.HardKernelReal _root_.DISFact.CtGraphs

variable {nf : ℕ} {Γ : CutGraph nf}

/-! ### Lines and vertices -/

/-- **[P4.h13.anti.v.a1]** The gluon lines of the reversed graph. -/
theorem gluonReps_rev : innerGluonReps (Γ := Γ.rev) = innerGluonReps (Γ := Γ) ∧ tgtGluonReps (Γ := Γ.rev) = tgtGluonReps (Γ := Γ) := by
  have h : gluonReps (Γ := Γ.rev) = gluonReps (Γ := Γ) := by
    have e : ∀ k : FieldKind nf, (k.dual == .gluon) = (k == .gluon) := fun k => by cases k <;> rfl
    exact congrArg (fun p => List.filter p (List.finRange Γ.g.nH))
      (funext fun h => congrArg (fun b => decide (h < Γ.g.pair h) && b) (e (Γ.g.field h)))
  constructor
  · unfold innerGluonReps; rw [h]
  · unfold tgtGluonReps; rw [h]

/-- **[P4.h13.anti.v.a2]** The factor of a quark line. -/
noncomputable def lineEps (Γ : CutGraph nf) (h : Fin Γ.g.nH) : ℂ := if Canon.isCut Γ h then -1 else 1

variable {T : TargetSubgraph nf} {t : Term Γ}

/-- **[P4.h13.anti.v.a3] A quark line read backwards.** -/
theorem revL_line (hT : t.kin.T = cjTarget T) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (hs : ∀ h, t.lsub (Γ.g.pair h) = t.lsub h) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) :
    RevL (lineEps Γ h) (quarkLineD t.factorTerm H η h) (quarkLineD (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair h)) := by
  obtain ⟨p, l, q, -, -, -⟩ := factor_rev hT
  set u' := (revTerm T t).factorTerm with hu'
  have hi : ∀ h, t.factorTerm.ins h = 1 := hins
  have hr : ∀ h, t.factorTerm.res h = none := hres
  have hi' : ∀ h, u'.ins h = 1 := hins
  have hr' : ∀ h, u'.res h = none := fun _ => rfl
  have hpp : Γ.g.pair (Γ.g.pair h) = h := Γ.g.pair_invol h
  have hTe : (Γ.rev.g.kind (Γ.rev.g.vtx (Γ.g.pair h)) == .target || Γ.rev.g.kind (Γ.rev.g.vtx (Γ.rev.g.pair (Γ.g.pair h))) == .target) =
      (Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) := by
    change (Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair h))) == .target) = _
    rw [hpp, Bool.or_comm]
  have hCe : Canon.isCut Γ.rev (Γ.g.pair h) = Canon.isCut Γ h := isCut_pair_eq h
  by_cases hTg : (Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target) = true
  · have hc : Canon.isCut Γ h = false := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hTg
      rcases hTg with h1 | h1 <;> simp [Canon.isCut, h1]
    rw [line_target _ hi H η hTg, line_target u' hi' (revSplit H) η (ho := Γ.g.pair h) (hTe.trans hTg)]
    simp only [lineEps, hc, Bool.false_eq_true, ite_false]
    exact revL_fone
  have hTg := Bool.eq_false_iff.2 hTg
  by_cases hc : Canon.isCut Γ h = true
  · have hsd : Γ.side (Γ.g.vtx (Γ.g.pair h)) = !Γ.side (Γ.g.vtx h) := by
      simp only [Canon.isCut, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
      cases h1 : Γ.side (Γ.g.vtx h) <;> cases h2 : Γ.side (Γ.g.vtx (Γ.g.pair h)) <;> simp_all
    simp only [lineEps, hc, ite_true]
    have key : ∀ (e : Fin Γ.g.nH), RevL (-1) [(1, [Atom.vec (cvec (t.factorTerm.propMom e H.loops))]), (1 * ltCoeff t.factorTerm H.dir e, [.lT])]
        [(1, [Atom.vec (cvec (u'.propMom e (revSplit H).loops))]), (1 * ltCoeff u' (revSplit H).dir e, [.lT])] := by
      intro e
      rw [show u'.propMom e (revSplit H).loops = _ from p e H.loops, show ltCoeff u' (revSplit H).dir e = _ from l H.dir e]
      refine revL_atoms fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> exact ⟨_, rfl⟩
    cases h1 : Γ.side (Γ.g.vtx h) with
    | true =>
      have h2 : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair h)) = false := by change Γ.side (Γ.g.vtx (Γ.g.pair h)) = false; rw [hsd, h1]; rfl
      rw [line_cut _ hi hr H η hTg hc h1, line_cut_right u' hi' hr' (revSplit H) η (ho := Γ.g.pair h) (hTe.trans hTg) (hCe.trans hc) h2,
        show Γ.rev.g.pair (Γ.g.pair h) = h from hpp]
      exact key h
    | false =>
      have h2 : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair h)) = true := by change Γ.side (Γ.g.vtx (Γ.g.pair h)) = true; rw [hsd, h1]; rfl
      rw [line_cut_right _ hi hr H η hTg hc h1, line_cut u' hi' hr' (revSplit H) η (ho := Γ.g.pair h) (hTe.trans hTg) (hCe.trans hc) h2]
      exact key (Γ.g.pair h)
  · have hc := Bool.eq_false_iff.2 hc
    have hsd : Γ.side (Γ.g.vtx (Γ.g.pair h)) = Γ.side (Γ.g.vtx h) := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hTg
      simp only [Canon.isCut, Bool.and_eq_false_iff, bne_eq_false_iff_eq] at hc
      rcases hc with (h1 | h1) | h1
      · exact absurd h1 hTg.1
      · exact absurd h1 hTg.2
      · exact h1.symm
    simp only [lineEps, hc, Bool.false_eq_true, ite_false]
    rw [line_prop _ hi hr H η hTg hc, line_prop u' hi' hr' (revSplit H) η (ho := Γ.g.pair h) (hTe.trans hTg) (hCe.trans hc)]
    have e1 : u'.propMom (Γ.g.pair h) (revSplit H).loops = lcNeg (t.factorTerm.propMom h H.loops) :=
      (p _ H.loops).trans (propMom_pair_term t.factorTerm h (hs h) H.loops)
    have e2 : ltCoeff u' (revSplit H).dir (Γ.g.pair h) = -ltCoeff t.factorTerm H.dir h := (l H.dir _).trans (ltCoeff_pair_neg t.factorTerm h (hs h) H.dir)
    have e3 : propFac u' (revSplit H) η (Γ.g.pair h) = propFac t.factorTerm H η h := by
      unfold propFac
      rw [show sqD u' (revSplit H) (Γ.g.pair h) = _ from (q H _).trans (sqD_pair t.factorTerm H h (hs h)),
        show Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair h)) = _ from hsd]
    rw [e1, e2, e3, cvec_lcNeg, mul_neg]
    exact .cons (revT_neg _ _).1 (.cons (revT_neg _ 0).2 .zero)

/-- **[P4.h13.anti.v.b1]** The end of a gluon term is a label or a sum of single atoms. -/
def EndOK : GEnd → Prop
  | .label => True
  | .lin ts => ∀ x ∈ ts, ∃ a, x.2 = [a]

/-- **[P4.h13.anti.v.b1]** The ends of all gluon terms [GE.E23a], in every gauge and with every mark. -/
theorem gluonTermsD_endOK (u : Term Γ) (H : HardSplit Γ) (η : ℝ) (h : Fin Γ.g.nH) : ∀ x ∈ gluonTermsD u H η h, EndOK x.2.1 ∧ EndOK x.2.2 := by
  intro x hx
  unfold gluonTermsD at hx
  dsimp only at hx
  split at hx <;> split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
    (first | (rcases hx with rfl | rfl | rfl) | (rcases hx with rfl | rfl) | (subst hx)) <;>
    simp [EndOK, vtxLine, vtxLineRev, momLine, fsmul]

/-- **[P4.h13.anti.v.b2] A vertex other than `ctQuark`** is a sum of single atoms, the same on the reversed graph. `b` starts a quark line at
the vertex, `b'` ends one. -/
theorem revL_vertex (hT : t.kin.T = cjTarget T) (H : HardSplit Γ) (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, EndOK e.2.2.1 ∧ EndOK e.2.2.2) {b b' : Fin Γ.g.nH} (hv : Γ.g.vtx b' = Γ.g.vtx b)
    (hk : ∀ f j, Γ.g.kind (Γ.g.vtx b) ≠ .ctQuark f j) :
    vertexLineD (Γ := Γ.rev) (revTerm T t).factorTerm pm ch (Γ.rev.g.vtx b') ++ ctVertexLineD (revTerm T t).factorTerm (revSplit H) pm b' =
        vertexLineD t.factorTerm pm ch (Γ.g.vtx b) ++ ctVertexLineD t.factorTerm H pm b ∧
      RevL (-1) (vertexLineD t.factorTerm pm ch (Γ.g.vtx b) ++ ctVertexLineD t.factorTerm H pm b)
        (vertexLineD t.factorTerm pm ch (Γ.g.vtx b) ++ ctVertexLineD t.factorTerm H pm b) := by
  have e1 : vertexLineD (Γ := Γ.rev) (revTerm T t).factorTerm pm ch (Γ.rev.g.vtx b') = vertexLineD t.factorTerm pm ch (Γ.g.vtx b) := by
    have hf : findField Γ.rev (Γ.g.vtx b) .gluon 0 = findField Γ (Γ.g.vtx b) .gluon 0 := findField_rev (Γ := Γ) (Γ.g.vtx b) .gluon 0
    have k1 : Γ.rev.g.kind (Γ.g.vtx b) = Γ.g.kind (Γ.g.vtx b) := rfl
    have k2 : Γ.rev.side (Γ.g.vtx b) = Γ.side (Γ.g.vtx b) := rfl
    have hv' : Γ.rev.g.vtx b' = Γ.g.vtx b := hv
    rw [hv']
    have hP := (factor_rev hT).2.2.2.2.1
    have hc : (revTerm T t).factorTerm.kin.charge = t.factorTerm.kin.charge := rfl
    have hg : (revTerm T t).factorTerm.kin.gaugeParam = t.factorTerm.kin.gaugeParam := rfl
    unfold vertexLineD
    rw [hf, hP, hc, hg, k1, k2]
    cases findField Γ (Γ.g.vtx b) .gluon 0 with
    | none => first | rfl | (cases Γ.g.kind (Γ.g.vtx b) <;> rfl)
    | some hg =>
      dsimp only
      have hq : List.find? (fun e : Fin Γ.g.nH × (ℂ × GEnd × GEnd) => e.1 == hg || Γ.rev.g.pair e.1 == hg) ch =
        List.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) ch := rfl
      cases hz : List.find? (fun e : Fin Γ.g.nH × (ℂ × GEnd × GEnd) => e.1 == hg || Γ.g.pair e.1 == hg) ch with
      | none => simp only [hq, hz]
      | some y => simp only [hq, hz]
  have e2 : ctVertexLineD (revTerm T t).factorTerm (revSplit H) pm b' = ctVertexLineD t.factorTerm H pm b := by
    have hk' : Γ.rev.g.kind (Γ.rev.g.vtx b') = Γ.g.kind (Γ.g.vtx b) := congrArg Γ.g.kind hv
    have hs' : Γ.rev.side (Γ.rev.g.vtx b') = Γ.side (Γ.g.vtx b) := congrArg Γ.side hv
    unfold ctVertexLineD
    rw [hk', hs']
    cases hq : Γ.g.kind (Γ.g.vtx b) <;> first | rfl | exact absurd hq (hk _ _) | skip
    obtain ⟨⟨c1, c2, c3, T', c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := t
    obtain rfl : T' = cjTarget T := hT
    rfl
  refine ⟨by rw [e1, e2], revL_atoms fun x hx => ?_⟩
  rcases List.mem_append.1 hx with hx | hx
  · unfold vertexLineD fsmul at hx
    dsimp only at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    dsimp only
    split at hy
    · split at hy <;> (simp only [List.mem_singleton] at hy; subst hy; exact ⟨_, rfl⟩)
    · split at hy
      · simp at hy
      · split at hy
        · simp at hy
        · next hg _ _ _ _ _ hfind =>
          have hm := hch _ (List.mem_of_find?_eq_some hfind)
          split at hy
          · split at hy <;> (simp only [List.mem_singleton] at hy; subst hy; exact ⟨_, rfl⟩)
          · next he =>
            split at he
            · rw [he] at hm; exact hm.1 y hy
            · rw [he] at hm; exact hm.2 y hy
  · unfold ctVertexLineD at hx
    dsimp only at hx
    split at hx
    · next hq => exact absurd hq (hk _ _)
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      split at hy <;> (simp only [List.mem_singleton] at hy; subst hy; exact ⟨_, rfl⟩)
    · simp at hx

/-! ### The chain -/

/-- **[P4.h13.anti.v.c1]** The places of a chain: `inl h` is the line of `h`, `inr h` the vertex where it starts. The order is the one of
[GE.E24f]. -/
def places : List (Fin Γ.g.nH) → List (Fin Γ.g.nH ⊕ Fin Γ.g.nH)
  | [] => []
  | [h] => [.inl h]
  | h :: k :: r => places (k :: r) ++ [.inr k, .inl h]

/-- **[P4.h13.anti.v.c1]** The factor of a place. -/
noncomputable def placeEps (Γ : CutGraph nf) : Fin Γ.g.nH ⊕ Fin Γ.g.nH → ℂ
  | .inl h => lineEps Γ h
  | .inr _ => -1

/-- **[P4.h13.anti.v.c2]** The factors [GE.E24f] as a map over the places. -/
theorem chainElemsD_places (u : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    ∀ hs : List (Fin Γ.g.nH), chainElemsD u H η pm hs ch = (places hs).map (Sum.elim (fun h => quarkLineD u H η h)
      fun h => vertexLineD u pm ch (Γ.g.vtx h) ++ ctVertexLineD u H pm h)
  | [] => rfl
  | [h] => rfl
  | h :: k :: r => by
    have ih := chainElemsD_places u H η pm ch (k :: r)
    rw [places, List.map_append, ← ih]
    simp [chainElemsD, List.flatMap_append]

/-- **[P4.h13.anti.v.c3]** The factors [GE.E24f] of the reversed chain. `pr k` is the half-edge before `k`. -/
theorem chainElemsD_rev (u' : Term Γ.rev) (H' : HardSplit Γ.rev) (η : ℝ) (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (V : Fin Γ.g.nH → List (FTerm (Fin 4 → ℂ))) : ∀ hs : List (Fin Γ.g.nH),
      hs.IsChain (fun a b => vertexLineD (Γ := Γ.rev) u' pm ch (Γ.rev.g.vtx (Γ.g.pair a)) ++ ctVertexLineD u' H' pm (Γ.g.pair a) = V b) →
      chainElemsD (Γ := Γ.rev) u' H' η pm (hs.reverse.map Γ.g.pair) ch =
        ((places hs).reverse.map (Sum.elim (fun h => quarkLineD u' H' η (Γ.g.pair h)) V))
  | [], _ => rfl
  | [h], _ => rfl
  | h :: k :: r, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := chainElemsD_rev u' H' η pm ch V (k :: r) hc.2
    have hsn : ∀ (l : List (Fin Γ.g.nH)) (x : Fin Γ.g.nH), l ≠ [] → chainElemsD (Γ := Γ.rev) u' H' η pm (l ++ [x]) ch =
        quarkLineD u' H' η x :: (vertexLineD (Γ := Γ.rev) u' pm ch (Γ.rev.g.vtx x) ++ ctVertexLineD u' H' pm x) ::
          chainElemsD (Γ := Γ.rev) u' H' η pm l ch := by
      intro l x hl
      cases l with
      | nil => exact absurd rfl hl
      | cons y l => simp [chainElemsD]
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, hsn _ _ (by simp), ih, places, List.reverse_append, hc.1]
    simp

/-- **[P4.h13.anti.v.d1] A graph with one open quark chain** `hs` from the quark leg `a` of the target to the antiquark leg `c`:
* a DIS graph without `ctQuark` vertices, whose chain [GE.E24] is `hs`;
* the target has the two legs `a` (left of the cut) and `c` (right of the cut) and no gluon leg, because `C T C` [R.15a.3.p2.v142] is `0` on
  other lists of legs;
* `loops`: both graphs have the same sign exponent [GE.E12b];
* `sign`: the number of vertices plus the number of cut lines of the chain is odd. It is so for two currents, gluons that end on the chain and
  a chain from the left to the right of the cut. -/
structure OpenQuarkChain (Γ : CutGraph nf) (vT : Fin Γ.g.nV) (hs : List (Fin Γ.g.nH)) (a c : Fin Γ.g.nH) (f g : Fin nf) : Prop where
  dis : Γ.IsDIS
  noCt : ∀ v f j, Γ.g.kind v ≠ .ctQuark f j
  target : (List.finRange Γ.g.nV).find? (fun v => Γ.g.kind v == .target) = some vT
  chain : ∀ u : Term Γ, u.pairProj = [] → u.kin.pdf = none → openChain u = some hs
  head : hs.head? = some a
  last : hs.getLast? = some (Γ.g.pair c)
  fa : Γ.g.field a = .quark f
  fc : Γ.g.field c = .antiquark g
  legs : hList Γ vT = [a, c] ∨ hList Γ vT = [c, a]
  sa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true
  sc : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false
  noGluon : tgtGluonReps (Γ := Γ) = []
  loops : closedFermionLoops (Γ := Γ.rev) = closedFermionLoops (Γ := Γ)
  sign : Odd (hs.length - 1 + hs.countP (Canon.isCut Γ))

section Chain

variable {vT : Fin Γ.g.nV} {hs : List (Fin Γ.g.nH)} {a c : Fin Γ.g.nH} {f g : Fin nf}

/-- **[P4.h13.anti.v.d2]** The ends of the chain. -/
theorem OpenQuarkChain.ends (hG : OpenQuarkChain Γ vT hs a c f g) : Γ.g.kind vT = .target ∧ Γ.g.vtx a = vT ∧ Γ.g.vtx c = vT ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target := by
  have hT : Γ.g.kind vT = .target := by simpa using List.find?_some hG.target
  have hm : ∀ h, h ∈ hList Γ vT → Γ.g.vtx h = vT := fun h hh => by simpa [hList] using hh
  have ha : Γ.g.vtx a = vT := hm a (by rcases hG.legs with h | h <;> simp [h])
  have hc : Γ.g.vtx c = vT := hm c (by rcases hG.legs with h | h <;> simp [h])
  exact ⟨hT, ha, hc, hG.dis.wf.no_target_selfloop a (ha ▸ hT), hG.dis.wf.no_target_selfloop c (hc ▸ hT)⟩

/-- **[P4.h13.anti.v.d3]** Consecutive lines meet at a vertex. -/
theorem OpenQuarkChain.steps (hG : OpenQuarkChain Γ vT hs a c f g) (t : Term Γ) (hpdf : t.kin.pdf = none) :
    hs.IsChain fun a b => Γ.g.vtx (Γ.g.pair a) = Γ.g.vtx b := by
  obtain ⟨_, h0, -, -, -, rfl⟩ := openChain_some (hG.chain { t with pairProj := [] } rfl hpdf)
  exact (isChain_walkQuark _ h0).imp fun a b h => (vtx_of_nextQuark h).1.symm

/-- **[P4.h13.anti.v.d4]** The first and the last place are the target lines. -/
theorem places_ends : ∀ {hs : List (Fin Γ.g.nH)} {a k : Fin Γ.g.nH}, hs.head? = some a → hs.getLast? = some k → a ≠ k →
    ∃ m, places hs = .inl k :: (m ++ [.inl a])
  | [], _, _, h, _, _ => by simp at h
  | [h], _, _, h1, h2, h3 => by simp at h1 h2; exact absurd (h1.symm.trans h2) h3
  | h :: b :: r, a, k, h1, h2, _ => by
    have key : ∀ (l : List (Fin Γ.g.nH)) (k : Fin Γ.g.nH), l.getLast? = some k → ∃ m, places l = .inl k :: m := by
      intro l
      induction l with
      | nil => simp
      | cons x l ih =>
        intro k hk
        cases l with
        | nil => simp at hk; exact ⟨[], by rw [hk]; rfl⟩
        | cons y l =>
          obtain ⟨m, hm⟩ := ih k (by simpa using hk)
          exact ⟨m ++ [.inr y, .inl x], by rw [places, hm]; rfl⟩
    obtain ⟨m, hm⟩ := key (b :: r) k (by simpa using h2)
    simp only [List.head?_cons, Option.some.injEq] at h1
    exact ⟨m ++ [.inr b], by rw [places, hm, h1]; simp⟩

/-- **[P4.h13.anti.v.d5]** The factor of the whole chain. -/
theorem prod_placeEps : ∀ hs : List (Fin Γ.g.nH), ((places hs).map (placeEps Γ)).prod = (-1 : ℂ) ^ (hs.length - 1 + hs.countP (Canon.isCut Γ))
  | [] => by simp [places]
  | [h] => by
    by_cases hc : Canon.isCut Γ h = true <;> simp [places, placeEps, lineEps, hc]
  | h :: k :: r => by
    rw [places, List.map_append, List.prod_append, prod_placeEps (k :: r)]
    by_cases hc : Canon.isCut Γ h = true
    · simp only [List.map_cons, List.map_nil, placeEps, lineEps, hc, ite_true, List.prod_cons, List.prod_nil, List.length_cons,
        List.countP_cons_of_pos hc]
      rw [show r.length + 1 + 1 - 1 + ((k :: r).countP (Canon.isCut Γ) + 1) = r.length + 1 - 1 + (k :: r).countP (Canon.isCut Γ) + 2 by omega, pow_add _ _ 2]
      ring
    · simp only [List.map_cons, List.map_nil, placeEps, lineEps, hc, Bool.false_eq_true, ite_false, List.prod_cons, List.prod_nil, List.length_cons,
        List.countP_cons_of_neg hc]
      rw [show r.length + 1 + 1 - 1 + (k :: r).countP (Canon.isCut Γ) = r.length + 1 - 1 + (k :: r).countP (Canon.isCut Γ) + 1 by omega, pow_succ]
      ring

/-- **[P4.h13.anti.v.d6]** The choices of one gluon term per inner gluon line [GE.E24l]. -/
noncomputable def gluonChoices (u : Term Γ) (H : HardSplit Γ) (η : ℝ) : List (List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :=
  ((innerGluonReps (Γ := Γ)).map fun h => (gluonTermsD u H η h).map fun x => (h, x)).sections

/-- **[P4.h13.anti.v.d6]** The entries of a choice. -/
theorem mem_of_forall₂ {A : Type*} {l : List A} {L : List (List A)} (h : List.Forall₂ (· ∈ ·) l L) : ∀ e ∈ l, ∃ m ∈ L, e ∈ m := by
  induction h with
  | nil => simp
  | cons h1 _ ih =>
    intro e he
    rcases List.mem_cons.1 he with rfl | he
    · exact ⟨_, List.mem_cons_self, h1⟩
    · obtain ⟨m, hm, h2⟩ := ih e he
      exact ⟨m, List.mem_cons_of_mem _ hm, h2⟩

/-- **[P4.h13.anti.v.d6]** The choices agree, and their ends are labels or single atoms. -/
theorem gluonChoices_rev (hT : t.kin.T = cjTarget T) (H : HardSplit Γ) (η : ℝ) :
    gluonChoices (revTerm T t).factorTerm (revSplit H) η = gluonChoices t.factorTerm H η ∧
    ∀ ch ∈ gluonChoices t.factorTerm H η, ∀ e ∈ ch, EndOK e.2.2.1 ∧ EndOK e.2.2.2 := by
  constructor
  · unfold gluonChoices
    rw [gluonReps_rev.1]
    refine congrArg List.sections (List.map_congr_left fun h _ => ?_)
    exact congrArg (List.map _) ((factor_rev hT).2.2.2.1 H η h)
  · intro ch hch e he
    have h1 := List.mem_sections.1 hch
    obtain ⟨m, hm, hem⟩ := mem_of_forall₂ h1 e he
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hem
    exact gluonTermsD_endOK _ H η h x hx

/-- **[P4.h13.anti.v.d7] The chain [GE.E24d] and its hard part [GE.E24w] read backwards.** -/
theorem revL_chain (hG : OpenQuarkChain Γ vT hs a c f g) (hT : t.kin.T = cjTarget T) (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1)
    (hres : ∀ h, t.res h = none) (hl : ∀ h, t.lsub (Γ.g.pair h) = t.lsub h) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode)
    {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))} (hch : ∀ e ∈ ch, EndOK e.2.2.1 ∧ EndOK e.2.2.2) :
    RevL (-1) (chainLineD t.factorTerm H η pm hs ch)
      (chainLineD (Γ := Γ.rev) (revTerm T t).factorTerm (revSplit H) η pm (hs.reverse.map Γ.g.pair) ch) ∧
    RevL (-1) (pairHardLineD t.factorTerm H η pm hs ch)
      (pairHardLineD (Γ := Γ.rev) (revTerm T t).factorTerm (revSplit H) η pm (hs.reverse.map Γ.g.pair) ch) ∧
    chainLineD t.factorTerm H η pm hs ch = pairHardLineD t.factorTerm H η pm hs ch := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hG.ends
  have hne : a ≠ Γ.g.pair c := fun h => k5 (by rw [← h, k2, k1])
  set V : Fin Γ.g.nH → List (FTerm (Fin 4 → ℂ)) := fun h => vertexLineD t.factorTerm pm ch (Γ.g.vtx h) ++ ctVertexLineD t.factorTerm H pm h with hV
  have h1 := chainElemsD_places t.factorTerm H η pm ch hs
  have h2 := chainElemsD_rev (revTerm T t).factorTerm (revSplit H) η pm ch V hs
    ((hG.steps t hpdf).imp fun x y hxy => (revL_vertex hT H pm ch hch hxy (hG.noCt _)).1)
  obtain ⟨m, hm⟩ := places_ends hG.head hG.last hne
  have hp : ∀ x, RevL (placeEps Γ x) (Sum.elim (fun h => quarkLineD t.factorTerm H η h) V x)
      (Sum.elim (fun h => quarkLineD (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair h)) V x) := by
    rintro (h | h)
    · exact revL_line hT hins hres hl H η h
    · exact (revL_vertex hT H pm ch hch (b' := h) rfl (hG.noCt _)).2
  have ea : placeEps Γ (.inl a) = 1 := by simp [placeEps, lineEps, Canon.isCut, k2, k1]
  have ec : placeEps Γ (.inl (Γ.g.pair c)) = 1 := by simp [placeEps, lineEps, Canon.isCut, Γ.g.pair_invol, k3, k1]
  have p1 : ((places hs).map (placeEps Γ)).prod = -1 := by rw [prod_placeEps, hG.sign.neg_one_pow]
  have p2 : (m.map (placeEps Γ)).prod = -1 := by
    rw [← p1, hm]; simp [ea, ec]
  have r1 := revL_foldr (placeEps Γ) _ _ (places hs) fun x _ => hp x
  have r2 := revL_foldr (placeEps Γ) _ _ m fun x _ => hp x
  rw [p1] at r1
  rw [p2] at r2
  have s1 : (((places hs).map (Sum.elim (fun h => quarkLineD t.factorTerm H η h) V)).drop 1).dropLast =
      m.map (Sum.elim (fun h => quarkLineD t.factorTerm H η h) V) := by
    rw [hm]; simp
  have s2 : (((places hs).reverse.map (Sum.elim (fun h => quarkLineD (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair h)) V)).drop 1).dropLast =
      m.reverse.map (Sum.elim (fun h => quarkLineD (revTerm T t).factorTerm (revSplit H) η (Γ.g.pair h)) V) := by
    rw [hm]; simp
  refine ⟨?_, ?_, ?_⟩
  · unfold chainLineD
    rw [h1, h2]
    exact r1.fsmul _
  · unfold pairHardLineD
    rw [h1, h2, s1, s2]
    exact r2.fsmul _
  · have hi : ∀ h, t.factorTerm.ins h = 1 := hins
    have l1 : quarkLineD t.factorTerm H η (Γ.g.pair c) = fone := line_target _ hi H η (by simp [Γ.g.pair_invol, k3, k1])
    have l2 : quarkLineD t.factorTerm H η a = fone := line_target _ hi H η (by simp [k2, k1])
    have f1 : ∀ x : List (FTerm (Fin 4 → ℂ)), fmul fone x = x := fun x => by simp [fmul, fone]
    have f2 : ∀ x : List (FTerm (Fin 4 → ℂ)), fmul x fone = x := fun x => by
      simp only [fmul, fone, List.map_cons, List.map_nil, mul_one, List.append_nil, List.flatMap_singleton', List.flatMap_pure_eq_map]
    unfold chainLineD pairHardLineD
    rw [h1, s1, hm]
    simp only [List.map_cons, List.map_append, List.map_nil, Sum.elim_inl, List.foldr_cons, l1, l2, foldr_snoc, f1, f2]
    rfl

/-- **[P4.h13.anti.v.d8]** Closed labels [GE.E24z3], word by word. -/
theorem pairedW_of_labelsPaired {ts : List (FTerm (Fin 4 → ℂ))} (h : labelsPaired ts = true) : ∀ x ∈ ts, PairedW x.2 := by
  intro x hx k
  by_cases h0 : labelCount k x.2 = 0
  · exact .inl h0
  right
  obtain ⟨b, hb, hl⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h0)
  rw [(Atom.hasLabel_iff k b).1 hl] at hb
  have h1 := List.all_eq_true.1 (List.all_eq_true.1 h x hx) _ hb
  simp only [beq_iff_eq] at h1
  rw [← h1]
  exact congrArg (fun p => List.countP p x.2) (funext fun b => by cases b <;> rfl)

/-- **[P4.h13.anti.v.d9] The Dirac matrix of the hard part** on the reversed graph is `C Mᵀ C`. -/
theorem hardMat_cj (hG : OpenQuarkChain Γ vT hs a c f g) (hT : t.kin.T = cjTarget T) (hpdf : t.kin.pdf = none) (hins : ∀ h, t.ins h = 1)
    (hres : ∀ h, t.res h = none) (hl : ∀ h, t.lsub (Γ.g.pair h) = t.lsub h) (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hlab : ∀ ch ∈ gluonChoices t.factorTerm H η, labelsPaired (pairHardLineD t.factorTerm H η pm hs ch) = true)
    (μ : Fin Γ.g.nH → Fin 4) (μ' : Fin Γ.rev.g.nH → Fin 4) :
    pairHardMatD (Γ := Γ.rev) (revTerm T t).factorTerm (revSplit H) η d pm (hs.reverse.map Γ.g.pair) μ' = cjM (pairHardMatD t.factorTerm H η d pm hs μ) ∧
    chainMatTD (Γ := Γ.rev) (revTerm T t).factorTerm (revSplit H) η d pm (hs.reverse.map Γ.g.pair) μ' = cjM (chainMatTD t.factorTerm H η d pm hs μ) := by
  obtain ⟨g1, g2⟩ := gluonChoices_rev hT H η
  have n1 := hG.noGluon
  have n2 : tgtGluonReps (Γ := Γ.rev) = [] := gluonReps_rev.2.trans n1
  have hflat : ∀ {F F' : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)) → List (FTerm (Fin 4 → ℂ))} (l : List (List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))),
      (∀ ch ∈ l, RevL (-1) (F ch) (F' ch)) → RevL (-1) (l.flatMap F) (l.flatMap F') := by
    intro F F' l
    induction l with
    | nil => intro _; exact .zero
    | cons x l ih => intro h; exact (h x List.mem_cons_self).append (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
  have key : ∀ {ts ts' : List (FTerm (Fin 4 → ℂ))}, RevL (-1) ts ts' → (∀ x ∈ ts, PairedW x.2) →
      flatMatD (revSplit H) d ts' = cjM (flatMatD H d ts) := by
    intro ts ts' h hp
    rw [flatMatD_rev H (revSplit H) hx hx rfl d (neg_ne_zero.2 one_ne_zero) h fun x hx _ => hp x hx]
    change (-1 : ℂ) • -cjM _ = _
    rw [neg_smul, one_smul, neg_neg]
  constructor
  · unfold pairHardMatD
    rw [n1, n2]
    simp only [List.map_nil, List.append_nil]
    change flatMatD _ d ((gluonChoices (revTerm T t).factorTerm (revSplit H) η).flatMap _) = cjM (flatMatD H d ((gluonChoices t.factorTerm H η).flatMap _))
    rw [g1]
    refine key (hflat _ fun ch hch => (revL_chain hG hT hpdf hins hres hl H η pm (g2 ch hch)).2.1) fun x hx => ?_
    obtain ⟨ch, hch, hx⟩ := List.mem_flatMap.1 hx
    exact pairedW_of_labelsPaired (hlab ch hch) x hx
  · unfold chainMatTD
    rw [n1, n2]
    simp only [List.map_nil, List.append_nil]
    change flatMatD _ d ((gluonChoices (revTerm T t).factorTerm (revSplit H) η).flatMap _) = cjM (flatMatD H d ((gluonChoices t.factorTerm H η).flatMap _))
    rw [g1]
    refine key (hflat _ fun ch hch => (revL_chain hG hT hpdf hins hres hl H η pm (g2 ch hch)).1) fun x hx => ?_
    obtain ⟨ch, hch, hx⟩ := List.mem_flatMap.1 hx
    rw [(revL_chain hG hT hpdf hins hres hl H η pm (g2 ch hch)).2.2] at hx
    exact pairedW_of_labelsPaired (hlab ch hch) x hx

end Chain

/-! ### The target sum -/

section Target

/-- **[P4.h13.anti.v.t1]** The momentum of a target leg as [GE.E11] reads it. -/
noncomputable def legMom (t : Term Γ) (ℓ : FullLoop Γ) (h : Fin Γ.g.nH) : LC :=
  let k := if Γ.side (Γ.g.vtx (Γ.g.pair h)) then t.vertexMom h ℓ else lcNeg (t.vertexMom h ℓ)
  if t.blobMap = some h then blobMapMom t.kin.q k else k

/-- **[P4.h13.anti.v.t2]** The target factor of two legs of known species. -/
theorem targetFactorOn_two (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (a c : Fin Γ.g.nH) {k0 k1 : FieldKind nf} (e0 : Γ.g.field a = k0)
    (e1 : Γ.g.field c = k1) (s0 : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) (s1 : Γ.side (Γ.g.vtx (Γ.g.pair c)) = false) :
    targetFactorOn t σ ℓ [a, c] = t.kin.T.amp [(k0, true), (k1, false)] ![legMom t ℓ a, legMom t ℓ c]
      (Fin.cons (cast (congrArg FieldKind.spinIdx e0) (σ a).1) (Fin.cons (cast (congrArg FieldKind.spinIdx e1) (σ c).1) finZeroElim))
      (Fin.cons (toColorIdx k0 (cast (congrArg evColor e0) (σ a).2)) (Fin.cons (toColorIdx k1 (cast (congrArg evColor e1) (σ c).2)) finZeroElim)) := by
  subst e0 e1
  have aux : ∀ b0 b1 : Bool, Γ.side (Γ.g.vtx (Γ.g.pair a)) = b0 → Γ.side (Γ.g.vtx (Γ.g.pair c)) = b1 →
      targetFactorOn t σ ℓ [a, c] = t.kin.T.amp [(Γ.g.field a, b0), (Γ.g.field c, b1)] ![legMom t ℓ a, legMom t ℓ c]
        (Fin.cons (σ a).1 (Fin.cons (σ c).1 finZeroElim)) (Fin.cons (toColorIdx _ (σ a).2) (Fin.cons (toColorIdx _ (σ c).2) finZeroElim)) := by
    rintro _ _ rfl rfl
    unfold targetFactorOn
    refine congr (congr (congrArg _ ?_) ?_) ?_ <;> funext x <;> match x with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
  exact aux _ _ s0 s1

/-- **[P4.h13.anti.v.t3]** A change of species keeps the spinor and colour index. -/
theorem idx_cast {k k' : FieldKind nf} (e : k = k') (x : k.spinIdx) (y : evColor k) :
    spin4 k' (cast (congrArg FieldKind.spinIdx e) x) = spin4 k x ∧ col3 k' (cast (congrArg evColor e) y) = col3 k y := by
  subst e; exact ⟨rfl, rfl⟩

variable {a c : Fin Γ.g.nH}

/-- **[P4.h13.anti.v.t4]** A sum over the assignments depends on the target's spinor indices only through their sums. -/
theorem sum_tgt_congr (hac : a ≠ c) (hTa : Γ.g.kind (Γ.g.vtx a) = .target) (hTc : Γ.g.kind (Γ.g.vtx c) = .target)
    (ha : CutGraph.isQuarkLike (Γ.g.field a)) (hc : CutGraph.isQuarkLike (Γ.g.field c)) (t : Term Γ) (G₁ G₂ : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ)
    (h : ∀ i j, ∑ x, ∑ y, G₁ x y i j = ∑ x, ∑ y, G₂ x y i j) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t σ *
        G₁ (spin4 (Γ.g.field a) (σ a).1) (spin4 (Γ.g.field c) (σ c).1) (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t σ *
        G₂ (spin4 (Γ.g.field a) (σ a).1) (spin4 (Γ.g.field c) (σ c).1) (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) := by
  have shift : ∀ (G : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ) (x y : Fin 4),
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t σ *
        G (spin4 (Γ.g.field a) (σ a).1) (spin4 (Γ.g.field c) (σ c).1) (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t σ *
        G (spin4 (Γ.g.field a) (σ a).1 + x) (spin4 (Γ.g.field c) (σ c).1 + y) (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) := by
    intro G x y
    symm
    refine Finset.sum_equiv (spinShift a c (Equiv.addRight x) (Equiv.addRight y)) (fun σ => ?_) fun σ _ => ?_
    · have et : tgtSpinOnly (spinShift a c (Equiv.addRight x) (Equiv.addRight y) σ) ↔ tgtSpinOnly σ := by
        refine forall_congr' fun h => imp_congr_right fun hT => ?_
        have h1 : h ≠ a := by rintro rfl; exact hT hTa
        have h2 : h ≠ c := by rintro rfl; exact hT hTc
        simp [spinShift, h1, h2]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, et]
    · have ea : spin4 (Γ.g.field a) (spinShift a c (Equiv.addRight x) (Equiv.addRight y) σ a).1 = spin4 (Γ.g.field a) (σ a).1 + x := by
        simp [spinShift, spin4_spinPerm ha]
      have ec : spin4 (Γ.g.field c) (spinShift a c (Equiv.addRight x) (Equiv.addRight y) σ c).1 = spin4 (Γ.g.field c) (σ c).1 + y := by
        simp [spinShift, spin4_spinPerm hc, hac.symm]
      have e2 : ∀ k, (spinShift a c (Equiv.addRight x) (Equiv.addRight y) σ k).2 = (σ k).2 := fun k => rfl
      rw [colorFactorD_congr t e2, ea, ec, e2, e2]
  have avg : ∀ G : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ,
      (16 : ℂ) * ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t σ *
        G (spin4 (Γ.g.field a) (σ a).1) (spin4 (Γ.g.field c) (σ c).1) (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t σ *
        ∑ x, ∑ y, G x y (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) := by
    intro G
    have h1 : ∀ S : ℂ, (16 : ℂ) * S = ∑ _x : Fin 4, ∑ _y : Fin 4, S := by intro S; simp; ring
    rw [h1, Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => shift G x y]
    rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [← Finset.mul_sum]
    congr 1
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp (Equiv.addLeft (spin4 (Γ.g.field a) (σ a).1))
      fun x => ∑ y, G x y (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2))
    exact Equiv.sum_comp (Equiv.addLeft (spin4 (Γ.g.field c) (σ c).1))
      fun y => G (spin4 (Γ.g.field a) (σ a).1 + x) y (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2)
  have h16 : (16 : ℂ) ≠ 0 := by norm_num
  refine mul_left_cancel₀ h16 ?_
  rw [avg, avg]
  exact Finset.sum_congr rfl fun σ _ => by rw [h]

variable {vT : Fin Γ.g.nV} {hs : List (Fin Γ.g.nH)} {f g : Fin nf}

/-- **[P4.h13.anti.v.t5] The target sum.** The amplitude of `C T C` against `N` is the one of `T` against `C Nᵀ C`. -/
theorem sum_target_cj (hG : OpenQuarkChain Γ vT hs a c f g) (hT : t.kin.T = cjTarget T)
    (hcol : ∀ σ, colorFactorD (revTerm T t).factorTerm (revAssign Γ σ) = colorFactorD t.factorTerm σ) (L : FullLoop Γ)
    (N : Matrix (Fin 4) (Fin 4) ℂ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ.rev => tgtSpinOnly σ), colorFactorD (revTerm T t).factorTerm σ *
        targetFactor (Γ := Γ.rev) (revTerm T t) σ L vT * cjM N (spin4 (Γ.rev.g.field a) (σ a).1) (spin4 (Γ.rev.g.field c) (σ c).1) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Assign Γ => tgtSpinOnly σ), colorFactorD t.factorTerm σ * targetFactor t σ L vT *
        N (spin4 (Γ.g.field c) (σ c).1) (spin4 (Γ.g.field a) (σ a).1) := by
  obtain ⟨k1, k2, k3, -, -⟩ := hG.ends
  have hac : a ≠ c := fun h => by have := hG.fa; rw [h, hG.fc] at this; cases this
  have he : targetFactorEdges t vT = [a, c] := by
    unfold targetFactorEdges
    rcases hG.legs with h | h <;> simp [h, hG.sa, hG.sc]
  have he' : targetFactorEdges (Γ := Γ.rev) (revTerm T t) vT = [a, c] := by
    have h : hList Γ.rev vT = [a, c] ∨ hList Γ.rev vT = [c, a] := hG.legs
    have sa : Γ.rev.side (Γ.rev.g.vtx (Γ.rev.g.pair a)) = true := hG.sa
    have sc : Γ.rev.side (Γ.rev.g.vtx (Γ.rev.g.pair c)) = false := hG.sc
    have z : ∀ l : List (Fin Γ.g.nH), l = [a, c] ∨ l = [c, a] → l.filter (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h))) ++
        l.filter (fun h => !Γ.side (Γ.g.vtx (Γ.g.pair h))) = [a, c] := by
      rintro _ (rfl | rfl) <;> simp [hG.sa, hG.sc]
    unfold targetFactorEdges
    rcases h with h | h <;> simp [h, sa, sc]
    · exact z _ (.inl rfl)
    · exact z _ (.inr rfl)
  have hm : ∀ h, legMom (Γ := Γ.rev) (revTerm T t) L h = legMom t L h := by
    intro h
    have hv := vertexMom_revTerm hT h L
    have hb : (revTerm T t).blobMap = t.blobMap := rfl
    have hs : Γ.rev.side (Γ.rev.g.vtx (Γ.rev.g.pair h)) = Γ.side (Γ.g.vtx (Γ.g.pair h)) := rfl
    have hq : (revTerm T t).kin.q = t.kin.q := by
      obtain ⟨⟨c1, c2, c3, T', c5, c6, c7, c8, c9, c10⟩, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := t
      obtain rfl : T' = cjTarget T := hT
      rfl
    unfold legMom
    dsimp only
    rw [hv, hs, hq]
    by_cases hc : t.blobMap = some h
    · rw [ite_eq_left hc, ite_eq_left (hb.trans hc)]
    · rw [ite_eq_right hc, ite_eq_right fun x => hc (hb.symm.trans x)]
  let B : Fin 4 → Fin 4 → Fin 3 → Fin 3 → ℂ := fun x y i j => T.amp [(.antiquark f, true), (.quark g, false)] ![legMom t L a, legMom t L c]
    (Fin.cons x (Fin.cons y finZeroElim)) (Fin.cons i (Fin.cons j finZeroElim))
  have t1 : ∀ σ : Assign Γ, targetFactor t σ L vT = ∑ x, ∑ y, DiracModel4.C x (spin4 (Γ.g.field a) (σ a).1) *
      DiracModel4.C (spin4 (Γ.g.field c) (σ c).1) y * B x y (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) := by
    intro σ
    rw [targetFactor_eq_on_of_edges he (by simp), targetFactorOn_two t σ L a c hG.fa hG.fc hG.sa hG.sc, hT]
    rw [← (idx_cast hG.fa (σ a).1 (σ a).2).1, ← (idx_cast hG.fa (σ a).1 (σ a).2).2, ← (idx_cast hG.fc (σ c).1 (σ c).2).1,
      ← (idx_cast hG.fc (σ c).1 (σ c).2).2]
    rfl
  have t2 : ∀ σ : Assign Γ, targetFactor (Γ := Γ.rev) (revTerm T t) (revAssign Γ σ) L vT =
      B (spin4 (Γ.g.field a) (σ a).1) (spin4 (Γ.g.field c) (σ c).1) (col3 (Γ.g.field a) (σ a).2) (col3 (Γ.g.field c) (σ c).2) := by
    intro σ
    have fa : Γ.rev.g.field a = .antiquark f := congrArg FieldKind.dual hG.fa
    have fc : Γ.rev.g.field c = .quark g := congrArg FieldKind.dual hG.fc
    refine (targetFactor_eq_on_of_edges (Γ := Γ.rev) he' (by simp) (revAssign Γ σ) L).trans
      ((targetFactorOn_two (Γ := Γ.rev) (revTerm T t) (revAssign Γ σ) L a c fa fc hG.sa hG.sc).trans ?_)
    rw [hm, hm]
    rw [← (dualIdx_labels _ (σ a)).1, ← (dualIdx_labels _ (σ a)).2.1, ← (dualIdx_labels _ (σ c)).1, ← (dualIdx_labels _ (σ c)).2.1]
    change _ = B (spin4 (Γ.rev.g.field a) (revAssign Γ σ a).1) (spin4 (Γ.rev.g.field c) (revAssign Γ σ c).1)
      (col3 (Γ.rev.g.field a) (revAssign Γ σ a).2) (col3 (Γ.rev.g.field c) (revAssign Γ σ c).2)
    rw [← (idx_cast fa (revAssign Γ σ a).1 (revAssign Γ σ a).2).1, ← (idx_cast fa (revAssign Γ σ a).1 (revAssign Γ σ a).2).2,
      ← (idx_cast fc (revAssign Γ σ c).1 (revAssign Γ σ c).2).1, ← (idx_cast fc (revAssign Γ σ c).1 (revAssign Γ σ c).2).2]
    rfl
  have sum4 : ∀ F : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℂ, ∑ x, ∑ y, ∑ p, ∑ q, F p q x y = ∑ p, ∑ q, ∑ y, ∑ x, F p q x y := by
    intro F
    calc _ = ∑ x, ∑ p, ∑ y, ∑ q, F p q x y := Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ p, ∑ x, ∑ y, ∑ q, F p q x y := Finset.sum_comm
      _ = ∑ p, ∑ x, ∑ q, ∑ y, F p q x y := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ p, ∑ q, ∑ x, ∑ y, F p q x y := Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
  refine Eq.trans ?_ (Eq.trans (sum_tgt_congr hac (k2 ▸ k1) (k3 ▸ k1) (by rw [hG.fa]; trivial) (by rw [hG.fc]; trivial) t.factorTerm
    (fun x y i j => B x y i j * cjM N x y) (fun x y i j => (∑ p, ∑ q, DiracModel4.C p x * DiracModel4.C y q * B p q i j) * N y x) fun i j => ?_) ?_)
  · refine (Finset.sum_equiv (revAssign Γ) (fun σ => ?_) fun σ _ => ?_).symm
    · have ht : tgtSpinOnly (revAssign Γ σ) ↔ tgtSpinOnly σ :=
        forall_congr' fun h => imp_congr Iff.rfl (Eq.congr_left (dualIdx_labels _ (σ h)).1)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht.symm
    · have e1 : spin4 (Γ.rev.g.field a) (revAssign Γ σ a).1 = _ := (dualIdx_labels _ (σ a)).1
      have e2 : spin4 (Γ.rev.g.field c) (revAssign Γ σ c).1 = _ := (dualIdx_labels _ (σ c)).1
      rw [hcol, t2, e1, e2, mul_assoc]
  · simp only [Finset.sum_mul]
    rw [sum4 fun p q x y => DiracModel4.C p x * DiracModel4.C y q * B p q i j * N y x]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    change _ * (DiracModel4.C * N.transpose * DiracModel4.C) p q = _
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    ring
  · refine Finset.sum_congr rfl fun σ _ => ?_
    rw [t1, mul_assoc]

end Target

/-! ### The pre-integrand -/

section Main

variable {vT : Fin Γ.g.nV} {hs : List (Fin Γ.g.nH)} {a c : Fin Γ.g.nH} {f g : Fin nf}

/-- **[P4.h13.anti.v.m1]** Without target gluons the chain matrices do not depend on the target's Lorentz labels. -/
theorem chainMat_const (u : Term Γ) (hn : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ) (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH))
    (μ : Fin Γ.g.nH → Fin 4) : chainMatTD u H η d pm hs μ = chainMatTD u H η d pm hs (fun _ => 0) ∧
      pairHardMatD u H η d pm hs μ = pairHardMatD u H η d pm hs (fun _ => 0) := by
  unfold chainMatTD pairHardMatD
  rw [hn]
  exact ⟨rfl, rfl⟩

/-- **[P4.h13.anti.v.m2]** The line matrix of a target line without insertions. -/
theorem lineMat_target_eq_one (u : Term Γ) (hins : ∀ h, u.ins h = 1) (ℓ : FullLoop Γ) (η : ℝ) {h : Fin Γ.g.nH}
    (hk : Γ.g.kind (Γ.g.vtx h) = .target ∨ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) = .target) : quarkLineMat u ℓ η h = 1 := by
  unfold quarkLineMat
  rcases hk with hk | hk <;> simp [hins, hk]

/-- **[P4.h13.anti.v.m3] The pre-integrand of the reversed graph** with the target `T` is the one of the graph with the target `C T C`, for a
graph with one open quark chain `hs`, without projections or with the projection `T_T` on the two target lines. The gauge, the marks of the
gluon lines, the approximators on the momenta (`vsub`, `lsub`) and the number of loops are free.
* `hcol`: the colour factors agree; [P4.h13.i10] gives this for at most one gluon line.
* `hins`, `hres`, `hl`: no insertions and residue rules on the quark lines, and both ends of a line have one momentum rule.
* `hlab`: every gluon and photon index is contracted within the chain; otherwise [N.E2] fails or is not an index sum. -/
theorem preIntegrandD_rev_of_labels (hG : OpenQuarkChain Γ vT hs a c f g) (hT : t.kin.T = cjTarget T) (hpdf : t.kin.pdf = none)
    (hpp : t.pairProj = [] ∨ t.pairProj = [.quark a c]) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (hl : ∀ h, t.lsub (Γ.g.pair h) = t.lsub h)
    (hcol : ∀ σ, colorFactorD (revTerm T t).factorTerm (revAssign Γ σ) = colorFactorD t.factorTerm σ)
    (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ)
    (hlab : ∀ pm, ∀ ch ∈ gluonChoices t.factorTerm H η, labelsPaired (pairHardLineD t.factorTerm H η pm hs ch) = true) :
    preIntegrandD (revTerm T t) (revSplit H) η d = preIntegrandD t H η d := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := hG.ends
  have hone : ∀ v w, Γ.g.kind v = .target → Γ.g.kind w = .target → v = w := by
    intro v w hv hw
    obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hG.dis.one_target
    have h1 : v ∈ Γ.verticesOfKind .target := by simp [CutGraph.verticesOfKind, hv]
    have h2 : w ∈ Γ.verticesOfKind .target := by simp [CutGraph.verticesOfKind, hw]
    rw [hx, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have oc : openChain { t with pairProj := [] } = some hs := hG.chain _ rfl hpdf
  have oc' : ∀ u : Term Γ.rev, u.pairProj = [] → u.kin.pdf = none → openChain u = some (hs.reverse.map Γ.g.pair) := fun u h1 h2 =>
    openChain_rev hG.dis.wf hG.dis.no_pdfOp hone h1 h2 oc
  have hd' : (hs.reverse.map Γ.g.pair).head? = some c := by
    rw [List.head?_map, List.head?_reverse, hG.last, Option.map_some, Γ.g.pair_invol]
  have ls' : (hs.reverse.map Γ.g.pair).getLast? = some (Γ.g.pair a) := by
    rw [List.getLast?_map, List.getLast?_reverse, hG.head, Option.map_some]
  have ht' : (List.finRange Γ.rev.g.nV).find? (fun v => Γ.rev.g.kind v == .target) = some vT := hG.target
  have hpdf' : (revTerm T t).kin.pdf = none := hpdf
  have hn' : tgtGluonReps (Γ := Γ.rev) = [] := gluonReps_rev.2.trans hG.noGluon
  have hph : photonSplit d (revTerm T t).factorTerm.kin.projectorP (revTerm T t).factorTerm.kin.q (revTerm T t).factorTerm.kin.Q
      (revTerm T t).factorTerm.kin.i = photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i := by
    rw [(factor_rev hT).2.2.2.2.1, (factor_rev hT).2.2.2.2.2]
    rfl
  have hM := fun pm => hardMat_cj hG hT hpdf hins hres hl H hx η d pm (hlab pm) (fun _ => 0) (fun _ => 0)
  rcases hpp with hpp | hpp
  · have hpp' : (revTerm T t).pairProj = [] := by change t.pairProj.map revPair = []; rw [hpp]; rfl
    have o1 : openChain t = some hs := hG.chain t hpp hpdf
    unfold preIntegrandD
    rw [hpdf, hpdf', o1, oc' _ hpp' hpdf', hG.target]
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, hd', ls', hG.head, hG.last]
    rw [hG.loops, hph]
    refine congrArg₂ (· * ·) rfl ?_
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) ((sum_target_cj hG hT hcol H.loops
      ((-(photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).1) •
          chainMatTD t.factorTerm H η d .metric hs (fun _ => 0) +
        (photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i).2 •
          chainMatTD t.factorTerm H η d .momenta hs (fun _ => 0))).trans (Finset.sum_congr rfl fun σ _ => ?_))
    · refine congrArg _ ?_
      rw [(chainMat_const (Γ := Γ.rev) _ hn' _ η d .metric _ _).1, (chainMat_const (Γ := Γ.rev) _ hn' _ η d .momenta _ _).1, (hM _).2, (hM _).2,
        map_add, map_smul, map_smul]
      have e : Γ.rev.g.pair (Γ.g.pair a) = a := Γ.g.pair_invol a
      rw [e]
    · refine congrArg _ ?_
      rw [(chainMat_const _ hG.noGluon _ η d .metric _ (fun h => spin4 (Γ.g.field h) (σ h).1)).1,
        (chainMat_const _ hG.noGluon _ η d .momenta _ (fun h => spin4 (Γ.g.field h) (σ h).1)).1, Γ.g.pair_invol]
  · have hpp' : (revTerm T t).pairProj = [.quark a c] := by change t.pairProj.map revPair = _; rw [hpp]; rfl
    have hac : a ≠ c := fun h => by have := hG.fa; rw [h, hG.fc] at this; cases this
    have hpac : Γ.g.pair c ≠ Γ.g.pair a := fun h => hac (by rw [← Γ.g.pair_invol a, ← h, Γ.g.pair_invol])
    have q1 : a ≠ Γ.g.pair a := fun h => k4 (by rw [← h, k2, k1])
    have q2 : a ≠ Γ.g.pair c := fun h => k5 (by rw [← h, k2, k1])
    have q3 : c ≠ Γ.g.pair a := fun h => k4 (by rw [← h, k3, k1])
    have q4 : c ≠ Γ.g.pair c := fun h => k5 (by rw [← h, k3, k1])
    have on1 : pairOnTargets hs t.pairProj = true := by
      rw [hpp]; simp [pairOnTargets, hG.head, hG.last, Γ.g.pair_invol]
    have on2 : pairOnTargets (Γ := Γ.rev) (hs.reverse.map Γ.g.pair) (revTerm T t).pairProj = true := by
      have e : Γ.rev.g.pair (Γ.g.pair a) = a := Γ.g.pair_invol a
      rw [hpp']; unfold pairOnTargets; dsimp only; rw [hd', ls']; simp [e, Γ.g.pair_invol]
    have pc1 : pairChain t = some hs := by
      unfold pairChain
      rw [hpp] at on1 ⊢
      rw [oc]
      simp [on1]
    have pc2 : pairChain (revTerm T t) = some (hs.reverse.map Γ.g.pair) := by
      unfold pairChain
      rw [hpp'] at on2 ⊢
      rw [oc' { revTerm T t with pairProj := [] } rfl hpdf']
      simp only [List.isEmpty_cons, Bool.false_eq_true, ite_false, on2, Bool.true_or, ite_true]
    rw [preIntegrandD_eq_PPD t hpdf (by rw [hpp]; simp), preIntegrandD_eq_PPD (revTerm T t) hpdf' (by rw [hpp']; simp),
      preIntegrandPPD_of_pairOnTargets _ _ _ pc1 hG.target on1 H η d, preIntegrandPPD_of_pairOnTargets _ _ _ pc2 ht' on2 (revSplit H) η d]
    unfold preIntegrandPPT
    rw [hpp, hpp', hG.head, hG.last, hd', ls']
    dsimp only
    rw [hG.loops, hph]
    refine congrArg₂ (· * ·) rfl ?_
    set A := photonSplit d t.factorTerm.kin.projectorP t.factorTerm.kin.q t.factorTerm.kin.Q t.factorTerm.kin.i with hA
    set M : Matrix (Fin 4) (Fin 4) ℂ := (-A.1) • pairHardMatD t.factorTerm H η d .metric hs (fun _ => 0) +
      A.2 • pairHardMatD t.factorTerm H η d .momenta hs (fun _ => 0) with hMd
    set gp : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨0, 1, 0⟩) with hgp
    set gn : Matrix (Fin 4) (Fin 4) ℂ := (1 / 2 : ℂ) • D4.γ (cvec ⟨1, 0, 0⟩) with hgn
    have hcg : cjM gp = gp := by rw [hgp, map_smul]; exact congrArg _ (cjM_slash _)
    have htr : Matrix.trace (cjM M * gn) = Matrix.trace (M * gn) := by
      rw [hgn, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul]
      exact congrArg _ (trace_cjM_mul_slash M _)
    refine Eq.trans (Finset.sum_congr rfl fun σ _ => ?_) ((sum_target_cj hG hT hcol H.loops (Matrix.trace (M * gn) • gp)).trans
      (Finset.sum_congr rfl fun σ _ => ?_))
    · refine congrArg _ ?_
      rw [(chainMat_const (Γ := Γ.rev) _ hn' _ η d .metric _ _).2, (chainMat_const (Γ := Γ.rev) _ hn' _ η d .momenta _ _).2, (hM _).1, (hM _).1]
      have e : (-A.1) • cjM (pairHardMatD t.factorTerm H η d .metric hs fun _ => 0) +
          A.2 • cjM (pairHardMatD t.factorTerm H η d .momenta hs fun _ => 0) = cjM M := by rw [hMd, map_add, map_smul, map_smul]
      rw [e]
      have h := sum_pairSpinFactor_pairFlow_of_antiquark (Γ := Γ.rev) (revTerm T t) H.loops η (fun h => spin4 (Γ.rev.g.field h) (σ h).1) (cjM M) a c f
        (congrArg FieldKind.dual hG.fa) hpac.symm q1 q2 q3 q4
      have l1 : quarkLineMat (Γ := Γ.rev) (revTerm T t) H.loops η (Γ.rev.g.pair a) = 1 := lineMat_target_eq_one (Γ := Γ.rev) (revTerm T t) hins _ η
        (.inr ((congrArg Γ.g.kind (congrArg Γ.g.vtx (Γ.g.pair_invol a))).trans (k2 ▸ k1)))
      have l2 : quarkLineMat (Γ := Γ.rev) (revTerm T t) H.loops η c = 1 := lineMat_target_eq_one (Γ := Γ.rev) (revTerm T t) hins _ η (.inl (k3 ▸ k1))
      rw [l1, l2, one_mul, mul_one] at h
      refine h.trans ?_
      rw [map_smul, hcg, ← htr]
      rfl
    · refine congrArg _ ?_
      rw [(chainMat_const _ hG.noGluon _ η d .metric _ (fun h => spin4 (Γ.g.field h) (σ h).1)).2,
        (chainMat_const _ hG.noGluon _ η d .momenta _ (fun h => spin4 (Γ.g.field h) (σ h).1)).2, ← hMd,
        pairFlow_quark_of_not_antiquark a c (by rw [hG.fa]; simp)]
      have h := sum_pairSpinFactor_update t H.loops η (fun h => spin4 (Γ.g.field h) (σ h).1) M a c hpac q4 q3 q2 q1
      rw [lineMat_target_eq_one t hins _ η (.inr (by rw [Γ.g.pair_invol, k3, k1])), lineMat_target_eq_one t hins _ η (h := a) (.inl (by rw [k2, k1])),
        one_mul, mul_one] at h
      exact h.symm

/-! ### Closed labels -/

/-- **[P4.h13.anti.v.l1]** The vertex where the line of `b` starts is a current or its counterterm. -/
def isPh (Γ : CutGraph nf) (b : Fin Γ.g.nH) : Bool :=
  match Γ.g.kind (Γ.g.vtx b) with
  | .current _ | .ctCurrent _ _ => true
  | _ => false

/-- **[P4.h13.anti.v.l1]** The gluon line of `r` ends at the vertex where the line of `b` starts, which is no current. -/
def atG (Γ : CutGraph nf) (r b : Fin Γ.g.nH) : Bool :=
  !isPh Γ b && match findField Γ (Γ.g.vtx b) .gluon 0 with
    | some hg => r == hg || Γ.g.pair r == hg
    | none => false

/-- **[P4.h13.anti.v.l2] Every index is contracted within the chain** `hs`: two currents, and both ends of every inner gluon line. -/
structure ClosedLabels (Γ : CutGraph nf) (hs : List (Fin Γ.g.nH)) : Prop where
  photon : hs.tail.countP (isPh Γ) = 2
  ctSlot : ∀ b ∈ hs.tail, ∀ f j, Γ.g.kind (Γ.g.vtx b) = .ctCurrent f j → findField Γ (Γ.g.vtx b) .gluon 0 = none
  gluon : ∀ r ∈ innerGluonReps (Γ := Γ), hs.tail.countP (atG Γ r) = 2

/-- **[P4.h13.anti.v.l3]** How often the label `k` occurs in a photon vertex with label `n`. -/
def phCnt (n : ℕ) : PhotonMode → ℕ → ℕ
  | .metric, k => if k = n then 1 else 0
  | .momenta, _ => 0

/-- **[P4.h13.anti.v.l3]** How often the label `k` occurs at the vertex where the line of `b` starts. -/
def vCnt (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (k : ℕ) (b : Fin Γ.g.nH) : ℕ :=
  if isPh Γ b then phCnt Γ.g.nH pm k else
  match findField Γ (Γ.g.vtx b) .gluon 0 with
  | none => 0
  | some hg =>
    match ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
    | none => 0
    | some (r, (_, e1, e2)) => if k = (r : ℕ) then (if r == hg then e1 else e2).labCount else 0

/-- **[P4.h13.anti.v.l3]** An end without labels, or a label. -/
def EndNL : GEnd → Prop
  | .label => True
  | .lin ts => NoLab ts

/-- **[P4.h13.anti.v.l4]** The labels at a vertex. -/
theorem vertex_count (u : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    (hch : ∀ e ∈ ch, EndNL e.2.2.1 ∧ EndNL e.2.2.2) {b : Fin Γ.g.nH}
    (he : ∀ v, Γ.g.kind v ≠ .eikonalG) (hk : ∀ f j, Γ.g.kind (Γ.g.vtx b) ≠ .ctQuark f j)
    (hs : ∀ f j, Γ.g.kind (Γ.g.vtx b) = .ctCurrent f j → findField Γ (Γ.g.vtx b) .gluon 0 = none) (k : ℕ) :
    ∀ x ∈ vertexLineD u pm ch (Γ.g.vtx b) ++ ctVertexLineD u H pm b, labelCount k x.2 = vCnt pm ch k b := by
  have h1 : ∀ n : ℕ, labelCount k [(Atom.idx n : Atom (Fin 4 → ℂ))] = if k = n then 1 else 0 := by
    intro n
    by_cases h : k = n
    · subst h; simp [labelCount, Atom.hasLabel]
    · simp [labelCount, Atom.hasLabel, h]
      exact fun e => h e.symm
  have h2 : ∀ v : Fin 4 → ℂ, labelCount k [(Atom.vec v)] = 0 := by intro v; simp [labelCount, Atom.hasLabel]
  intro x hx
  by_cases hp : isPh Γ b = true
  · have hv : vCnt pm ch k b = phCnt Γ.g.nH pm k := by simp [vCnt, hp]
    rw [hv]
    rcases List.mem_append.1 hx with hx | hx
    · unfold vertexLineD fsmul at hx
      dsimp only at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      dsimp only
      cases hq : Γ.g.kind (Γ.g.vtx b) <;> simp only [isPh, hq, Bool.false_eq_true] at hp
      · simp only [hq] at hy
        cases pm <;> (simp only [List.mem_singleton] at hy; subst hy)
        · exact h1 _
        · exact h2 _
      · simp only [hq, hs _ _ hq, List.not_mem_nil] at hy
    · unfold ctVertexLineD fsmul at hx
      dsimp only at hx
      cases hq : Γ.g.kind (Γ.g.vtx b) <;> simp only [isPh, hq, Bool.false_eq_true] at hp
      · simp only [hq, List.not_mem_nil] at hx
      · simp only [hq] at hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        cases pm <;> (simp only [List.mem_singleton] at hy; subst hy)
        · exact h1 _
        · exact h2 _
  · have hc : ctVertexLineD u H pm b = [] := by
      unfold ctVertexLineD
      dsimp only
      split
      · next hq => exact absurd hq (hk _ _)
      · next hq => exact absurd (by simp [isPh, hq]) hp
      · rfl
    rw [hc, List.append_nil] at hx
    unfold vertexLineD fsmul at hx
    dsimp only at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    simp only [vCnt, hp, Bool.false_eq_true, ite_false]
    split at hy
    · next hq => exact absurd (by simp [isPh, hq]) hp
    · cases hf : findField Γ (Γ.g.vtx b) .gluon 0 with
      | none => simp [hf] at hy
      | some hg =>
        simp only [hf] at hy
        dsimp only
        cases hz : ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
        | none => simp [hz] at hy
        | some e =>
          obtain ⟨r, c0, e1, e2⟩ := e
          have hm := hch _ (List.mem_of_find?_eq_some hz)
          simp only [hz] at hy
          dsimp only
          have hm' : EndNL (if (r == hg) = true then e1 else e2) := by split; exacts [hm.1, hm.2]
          revert hy hm'
          generalize (if (r == hg) = true then e1 else e2) = e
          intro hy hm'
          cases e with
          | label =>
            simp only [he, ite_false, List.mem_singleton] at hy
            subst hy
            exact h1 _
          | lin ts =>
            simp only [GEnd.labCount, ite_self]
            exact hm' y hy k

/-- **[P4.h13.anti.v.l5]** The labels of an ordered product. -/
theorem foldr_count {K : Type*} (F : K → List (FTerm (Fin 4 → ℂ))) (n : K → ℕ) (k : ℕ) (l : List K) (h : ∀ p ∈ l, ∀ y ∈ F p, labelCount k y.2 = n p) :
    ∀ x ∈ (l.map F).foldr fmul fone, labelCount k x.2 = (l.map n).sum := by
  induction l with
  | nil => intro x hx; simp only [List.map_nil, List.foldr_nil, fone, List.mem_singleton] at hx; subst hx; rfl
  | cons p l ih =>
    intro x hx
    simp only [List.map_cons, List.foldr_cons, fmul, List.mem_flatMap, List.mem_map] at hx
    obtain ⟨y, hy, z, hz, rfl⟩ := hx
    have h1 := h p List.mem_cons_self y hy
    have h2 := ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) z hz
    simp only [labelCount] at h1 h2
    simp only [labelCount, List.countP_append, List.map_cons, List.sum_cons, h1, h2]

/-- **[P4.h13.anti.v.l5]** A sum over the vertices of the chain. -/
theorem places_sum (v : Fin Γ.g.nH → ℕ) : ∀ hs : List (Fin Γ.g.nH), ((places hs).map (Sum.elim (fun _ => 0) v)).sum = (hs.tail.map v).sum ∧
    ∀ b, Sum.inr b ∈ places hs → b ∈ hs.tail
  | [] => ⟨rfl, by simp [places]⟩
  | [h] => ⟨rfl, by simp [places]⟩
  | h :: k :: r => by
    obtain ⟨i1, i2⟩ := places_sum v (k :: r)
    constructor
    · rw [places, List.map_append, List.sum_append, i1]
      simp [add_comm]
    · intro b hb
      rw [places] at hb
      rcases List.mem_append.1 hb with hb | hb
      · exact List.mem_cons_of_mem _ (i2 b hb)
      · simp at hb; subst hb; exact List.mem_cons_self

/-- **[P4.h13.anti.v.l6]** The number of times a label occurs on the chain. -/
theorem sum_vCnt (hC : ClosedLabels Γ hs) (u : Term Γ) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))}
    (hch : ch ∈ gluonChoices u H η) (k : ℕ) : (hs.tail.map (vCnt pm ch k)).sum = 0 ∨ (hs.tail.map (vCnt pm ch k)).sum = 2 := by
  have hsum : ∀ (l : List (Fin Γ.g.nH)) (p : Fin Γ.g.nH → Bool) (L : ℕ), (l.map fun b => if p b then L else 0).sum = l.countP p * L := by
    intro l p L
    induction l with
    | nil => simp
    | cons b l ih => by_cases h : p b = true <;> simp [List.countP_cons, h, ih, add_mul, add_comm]
  obtain ⟨hfst, hmem⟩ : ch.map Prod.fst = innerGluonReps (Γ := Γ) ∧ ∀ e ∈ ch, e.2 ∈ gluonTermsD u H η e.1 := by
    have h1 := List.mem_sections.1 hch
    unfold gluonChoices at hch
    revert h1
    generalize innerGluonReps (Γ := Γ) = R
    intro h1
    clear hch
    induction R generalizing ch with
    | nil => cases h1; simp
    | cons r R ih =>
      cases h1 with
      | cons h2 h3 =>
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h2
        obtain ⟨j1, j2⟩ := ih h3
        refine ⟨by simp [j1], ?_⟩
        intro e he
        rcases List.mem_cons.1 he with rfl | he
        · exact hx
        · exact j2 e he
  have hrep : ∀ e ∈ ch, e.1 ∈ innerGluonReps (Γ := Γ) := fun e he => hfst ▸ List.mem_map_of_mem he
  have hlt : ∀ r ∈ innerGluonReps (Γ := Γ), r < Γ.g.pair r := by
    intro r hr
    simp only [innerGluonReps, gluonReps, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hr
    exact hr.1.2.1
  have hnd : (ch.map Prod.fst).Nodup := by rw [hfst]; exact ((List.nodup_finRange _).filter _).filter _
  by_cases hkn : k = Γ.g.nH
  · have h1 : ∀ b, vCnt pm ch k b = if isPh Γ b then phCnt Γ.g.nH pm k else 0 := by
      intro b
      unfold vCnt
      by_cases hp : isPh Γ b = true
      · simp only [hp, ite_true]
      · simp only [hp, Bool.false_eq_true, ite_false]
        split
        · rfl
        · split
          · rfl
          · next r _ _ _ _ => exact ite_eq_right fun h => absurd r.2 (by omega)
    rw [List.map_congr_left fun b _ => h1 b, hsum, hC.photon]
    cases pm <;> simp [phCnt, hkn]
  have hp0 : phCnt Γ.g.nH pm k = 0 := by cases pm; exacts [ite_eq_right hkn, rfl]
  by_cases hex : ∃ e ∈ ch, (e.1 : ℕ) = k
  · obtain ⟨⟨r, c0, e1, e2⟩, he0, hrk⟩ := hex
    dsimp only at hrk
    have hL : e1.labCount = e2.labCount := by
      rcases gluonTermsD_ends u H η r _ (hmem _ he0) with ⟨h1, h2⟩ | ⟨ts, us, h1, h2, -, -⟩ <;> dsimp only at h1 h2 <;> rw [h1, h2] <;> rfl
    have hle : e2.labCount ≤ 1 := by cases e2 <;> simp [GEnd.labCount]
    have hr := hrep _ he0
    have h1 : ∀ b, vCnt pm ch k b = if atG Γ r b then e2.labCount else 0 := by
      intro b
      unfold vCnt atG
      by_cases hp : isPh Γ b = true
      · simp only [hp, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false, hp0]
      · simp only [hp, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
        cases hf : findField Γ (Γ.g.vtx b) .gluon 0 with
        | none => simp
        | some hg =>
          dsimp only
          cases hz : ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) with
          | none =>
            have := List.find?_eq_none.1 hz _ he0
            dsimp only at this ⊢
            exact (ite_eq_right this).symm
          | some e =>
            obtain ⟨r', c', e1', e2'⟩ := e
            have hm := List.mem_of_find?_eq_some hz
            have hpr := List.find?_some hz
            dsimp only at hpr ⊢
            by_cases hrr : r' = r
            · subst hrr
              have := List.inj_on_of_nodup_map hnd hm he0 rfl
              simp only [Prod.mk.injEq, true_and] at this
              obtain ⟨-, rfl, rfl⟩ := this
              rw [ite_eq_left hrk.symm, ite_eq_left hpr]
              split
              · exact hL
              · rfl
            · rw [ite_eq_right fun h => hrr (Fin.ext (by omega))]
              refine (ite_eq_right fun h => hrr ?_).symm
              have l1 := hlt _ (hrep _ hm)
              have l2 := hlt _ hr
              dsimp only at l1
              simp only [Bool.or_eq_true, beq_iff_eq] at hpr h
              rcases hpr with h3 | h3 <;> rcases h with h4 | h4
              · exact h3.trans h4.symm
              · exfalso
                have : Γ.g.pair r' = r := by rw [h3, ← h4, Γ.g.pair_invol]
                rw [this] at l1; rw [h4, ← h3] at l2; exact absurd l1 (not_lt.2 l2.le)
              · exfalso
                have : Γ.g.pair r = r' := by rw [h4, ← h3, Γ.g.pair_invol]
                rw [this] at l2; rw [h3, ← h4] at l1; exact absurd l1 (not_lt.2 l2.le)
              · rw [← Γ.g.pair_invol r', h3, ← h4, Γ.g.pair_invol]
    rw [List.map_congr_left fun b _ => h1 b, hsum, hC.gluon r hr]
    omega
  · left
    have h1 : ∀ b, vCnt pm ch k b = 0 := by
      intro b
      unfold vCnt
      split
      · exact hp0
      · split
        · rfl
        · split
          · rfl
          · next hz => exact ite_eq_right fun h => hex ⟨_, List.mem_of_find?_eq_some hz, h.symm⟩
    rw [List.map_congr_left fun b _ => h1 b]
    simp

/-- **[P4.h13.anti.v.l7]** The labels of the hard part are closed. -/
theorem labels_closed (hG : OpenQuarkChain Γ vT hs a c f g) (hC : ClosedLabels Γ hs) (hT : t.kin.T = cjTarget T) (hpdf : t.kin.pdf = none)
    (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none) (hl : ∀ h, t.lsub (Γ.g.pair h) = t.lsub h) (H : HardSplit Γ) (η : ℝ) (pm : PhotonMode) :
    ∀ ch ∈ gluonChoices t.factorTerm H η, labelsPaired (pairHardLineD t.factorTerm H η pm hs ch) = true := by
  intro ch hch
  have hE := (gluonChoices_rev hT H η).2 ch hch
  have hN : ∀ e ∈ ch, EndNL e.2.2.1 ∧ EndNL e.2.2.2 := by
    intro e he
    obtain ⟨m, hm, hem⟩ := mem_of_forall₂ (List.mem_sections.1 hch) e he
    obtain ⟨h, -, rfl⟩ := List.mem_map.1 hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hem
    rcases gluonTermsD_ends _ H η h x hx with ⟨h1, h2⟩ | ⟨ts, us, h1, h2, h3, h4⟩ <;> dsimp only <;> rw [h1, h2]
    · exact ⟨trivial, trivial⟩
    · exact ⟨h3, h4⟩
  rw [← (revL_chain hG hT hpdf hins hres hl H η pm hE).2.2]
  refine List.all_eq_true.2 fun x hx => List.all_eq_true.2 fun b hb => ?_
  unfold chainLineD fsmul at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  rw [chainElemsD_places] at hy
  cases b with
  | vec v => rfl
  | lT => rfl
  | idx k =>
    have h1 := foldr_count _ (Sum.elim (fun _ => 0) (vCnt pm ch k)) k (places hs) (by
      rintro (p | p) hp z hz
      · exact noLab_quarkLineD _ H η p z hz k
      · exact vertex_count _ H pm ch hN hG.dis.no_eikonal (hG.noCt _) (hC.ctSlot p ((places_sum (fun _ => 0) hs).2 p hp)) k z hz) y hy
    rw [(places_sum _ hs).1] at h1
    have h0 : 0 < labelCount k y.2 := List.countP_pos_iff.2 ⟨_, hb, by simp [Atom.hasLabel]⟩
    have h2 : labelCount k y.2 = 2 := by rcases sum_vCnt hC t.factorTerm H η pm hch k with h | h <;> omega
    dsimp only
    rw [beq_iff_eq, ← h2]
    exact congrArg (fun p => List.countP p y.2) (funext fun b => by cases b <;> rfl)

/-- **[P4.h13.anti.v] Charge conjugation of the pre-integrand:** on the reversed graph with the target `T` it is the one of the graph with the
target `C T C`, for a graph with one open quark chain `hs`, without projections or with the projection `T_T` on the two target lines. Each
hypothesis on the graph can be checked graph by graph. The gauge, the marks of the gluon lines, the approximators on the momenta (`vsub`, `lsub`), the number of
loops and `d` are free.
* `hC`: every gluon and photon index is contracted within the chain; otherwise [N.E2] fails or is not an index sum.
* `hcol`: the colour factors agree. [P4.h13.i10] gives this for at most one gluon line; the generators are transposed, so it needs both ends of
  each gluon on the chain.
* `hins`, `hres`, `hl`: no insertions and residue rules on the quark lines (`C` does not keep a general insertion), and one momentum rule for
  both ends of a line. -/
theorem preIntegrandD_rev (hG : OpenQuarkChain Γ vT hs a c f g) (hC : ClosedLabels Γ hs) (hT : t.kin.T = cjTarget T) (hpdf : t.kin.pdf = none)
    (hpp : t.pairProj = [] ∨ t.pairProj = [.quark a c]) (hins : ∀ h, t.ins h = 1) (hres : ∀ h, t.res h = none)
    (hl : ∀ h, t.lsub (Γ.g.pair h) = t.lsub h)
    (hcol : ∀ σ, colorFactorD (revTerm T t).factorTerm (revAssign Γ σ) = colorFactorD t.factorTerm σ)
    (H : HardSplit Γ) (hx : H.extra = true) (η : ℝ) (d : ℂ) : preIntegrandD (revTerm T t) (revSplit H) η d = preIntegrandD t H η d :=
  preIntegrandD_rev_of_labels hG hT hpdf hpp hins hres hl hcol H hx η d (labels_closed hG hC hT hpdf hins hres hl H η)

end Main

/-! ### Test on the rung -/

section Test

/-- **[P4.h13.anti.v.r1]** The rung has one open quark chain. -/
theorem ladder_openQuarkChain (f : Fin nf) :
    OpenQuarkChain (ladderG f) (0 : Fin 5) [(0 : Fin 12), 6, 2, 4, 9] (0 : Fin 12) (1 : Fin 12) f f where
  dis := (isDIS_real f).1
  noCt v f' j := by
    change Fin 5 at v
    fin_cases v <;> simp
  target := by simp (config := {decide := true}) [List.finRange_succ]
  chain u h1 h2 := (openChain_eq_base u h1).trans ((ladderG_oneGluonChain f).chain _ _ h2)
  head := rfl
  last := rfl
  fa := rfl
  fc := rfl
  legs := by
    left
    simp (config := {decide := true}) [hList, List.finRange_succ]
  sa := rfl
  sc := rfl
  noGluon := by simp (config := {decide := true}) [tgtGluonReps, gluonReps, List.finRange_succ]
  loops := by
    rw [(rev_target f).2]
    refine (closedFermionLoops_of_uncut (a := false) rfl ?_).symm
    simp (config := {decide := true}) [uncutFermionLoops, walkQuark, nextQuark, findField, hList, List.finRange_succ]
  sign := by simp (config := {decide := true}) [Canon.isCut, List.countP_cons]

/-- **[P4.h13.anti.v.r2]** Every index of the rung is contracted within its chain. -/
theorem ladder_closedLabels (f : Fin nf) : ClosedLabels (ladderG f) [(0 : Fin 12), 6, 2, 4, 9] where
  photon := by simp (config := {decide := true}) [isPh, List.countP_cons]
  ctSlot b hb f' j h := by
    exfalso
    revert h
    change Fin 12 at b
    fin_cases b <;> simp
  gluon := by
    have h : innerGluonReps (Γ := ladderG f) = [(8 : Fin 12)] := by
      simp (config := {decide := true}) [innerGluonReps, gluonReps, List.finRange_succ]
    rw [h]
    intro r hr
    obtain rfl := List.mem_singleton.1 hr
    simp (config := {decide := true}) [atG, isPh, findField, hList, List.finRange_succ, List.countP_cons]

/-- **[P4.h13.anti.v.r3] Test of [P4.h13.anti.v]:** the equality [P4.h13.anti.m.b3] on the rung, here for every `d` and every routing. -/
theorem preIntegrandD_ladder_rev_general {f : Fin nf} {R : MomentumRouting (ladderG f)} {K : Kin nf} (hT : K.T = cjTarget T) (hpdf : K.pdf = none)
    (l : List (UVSub (ladderG f))) (H : HardSplit (ladderG f)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD (revTerm T (realT0 K R l)) (revSplit H) η d = preIntegrandD (realT0 K R l) H η d := by
  obtain ⟨⟨-, hs⟩, -⟩ := lsub_six_four (R := R) K l
  have hpp : (realT0 K R l).pairProj = [.quark (0 : Fin 12) (1 : Fin 12)] := by
    simp [pairRegionTerm, addPair, kGluonsExcept, onShellHard, momProj, Term.base]
  exact preIntegrandD_rev (ladder_openQuarkChain f) (ladder_closedLabels f) hT hpdf (.inr hpp) (fun _ => rfl) (fun _ => rfl) hs
    (colorFactorD_rev (quarkLineKinds_ladder f) _ _) H hx η d

end Test

end DISFact.GE
