import DISFact.Assembly.HardKernelOneCut
import DISFact.Assembly.HardKernelCt
import DISFact.Assembly.CtHandbagRelabelPair

/-!
# The counterterm graphs of the partonic side, for every labelling (P4.h13)

The values [P4.h13.z11], [P4.h13.z12], [P4.h13.z18], [P4.h13.z19] of the two `ctCurrent` graphs and the two cut-line `ctQuark` graphs
hold for every labelling (`disOneLoop_ctCurrent_relabel`, `disOneLoop_ctCut_relabel`).
* `numerator_line_unrelabel`: the numerator [G.37.E28] of a relabelled graph without gluons, residue rules [GE.11g] included;
* `struckLines_relabel`, `struckCt_relabel`: the residue term [GE.E27r] of a relabelled graph;
* `externalPoint_relabel`, `disEndpoint_tree_unrelabel`: external point and endpoint value without a loop.
-/

namespace DISFact.HardKernelReal

open Complex Set Filter Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

-- as in `HardKernelVertexAgree.lean`: do not unfold the set of labellings of a concrete graph
attribute [local irreducible] CtGraphs.labellings

/-! ### Chains without gluons, with residue rules -/

/-- **[P4.h13.y20]** The residue rules [GE.11g] `cut` and `prop` of a relabelled term. -/
def ResRel (t : Term Γ) (t' : Term (Γ.relabel σV σH)) : Prop :=
  ∀ h, (t'.res (σH h) = some .cut ∧ t.res h = some .cut) ∨ (t'.res (σH h) = some .prop ∧ t.res h = some .prop) ∨
    (t'.res (σH h) = none ∧ t.res h = none)

/-- **[P4.h13.y21]** The quark line [GE.E22] with residue rules transports. -/
theorem quarkLineD_res_unrelabel (t : Term Γ) (t' : Term (Γ.relabel σV σH))
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), t'.propMom (σH h) L = t.propMom h L)
    (hins : ∀ h, t'.ins (σH h) = t.ins h) (hres : ResRel t t') (H : HardSplit (Γ.relabel σV σH)) (η : ℝ)
    (ho : Fin Γ.g.nH) :
    quarkLineD t' H η (σH ho) = quarkLineD t ⟨H.dir, H.loops, H.lsq, H.extra⟩ η ho := by
  have hpo := hp ho H.loops
  have hpi := hp (Γ.g.pair ho) H.loops
  have hlo := ltCoeff_unrelabel_of t t' hp H.dir ho
  have hli := ltCoeff_unrelabel_of t t' hp H.dir (Γ.g.pair ho)
  simp only [quarkLineD, relabel_pair, relabel_vtx, relabel_kind, relabel_side, isCut_relabel,
    sqD, momLine, hins]
  rcases hres ho with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩ <;> rw [r1, r2] <;>
    cases hs : Γ.side (Γ.g.vtx ho) <;>
    simp only [Bool.false_eq_true, ↓reduceIte, hpo, hlo, hpi, hli]

/-- **[P4.h13.y22]** The chain factors [GE.E24f] without gluons transport. -/
theorem chainElemsD_res_unrelabel (t : Term Γ) (t' : Term (Γ.relabel σV σH)) (hkin : t'.kin = t.kin)
    (hp : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), t'.propMom (σH h) L = t.propMom h L)
    (hv : ∀ (h : Fin Γ.g.nH) (L : FullLoop Γ), t'.vertexMom (σH h) L = t.vertexMom h L)
    (hins : ∀ h, t'.ins (σH h) = t.ins h) (hres : ResRel t t') (H : HardSplit (Γ.relabel σV σH)) (η : ℝ)
    (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH)) :
    chainElemsD t' H η pm (σH h0 :: rest.map σH) [] =
      chainElemsD t ⟨H.dir, H.loops, H.lsq, H.extra⟩ η pm (h0 :: rest) [] := by
  simp only [chainElemsD]
  erw [← List.map_reverse, List.flatMap_map]
  simp only [quarkLineD_res_unrelabel t t' hp hins hres, ctVertexLineD_unrelabel_of t t' hkin hp hv,
    relabel_vtx, vertexLineD_nil_unrelabel_of t t' hkin]

/-- **[P4.h13.y23]** A quark line from the target leg `a` to the target leg `b` through all vertices, without gluons. -/
structure LineGraph (Γ : CutGraph nf) (f : Fin nf) (a b : Fin Γ.g.nH) (hs : List (Fin Γ.g.nH)) : Prop where
  dis : Γ.IsDIS
  pos : 0 < Γ.g.nV
  src : ∑ v, qSource Γ v = 0
  legs : partonicTreeLegs Γ (.quark f)
  tgt : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ↔ h = a ∨ h = b
  sa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true
  sb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false
  noGluon : ∀ h, Γ.g.field h ≠ .gluon
  noOp : ∀ v, isPdfOp (Γ := Γ) v = false
  noEik : ∀ v, Γ.g.kind v ≠ .eikonalG
  slots : ∀ v f, ((hList Γ v).filter fun h => Γ.g.field h = f).length ≤ 1
  fix : ∀ h, Γ.g.pair h ≠ h
  sym : ∀ (σ : Assign Γ) h, pairColorFactor σ (Γ.g.pair h) = pairColorFactor σ h
  acyc : ∀ h : Fin Γ.g.nH, h ∉ walkQuark Γ.g.nH h
  one : ∃ vT, (∀ v, Γ.g.kind v = .target ↔ v = vT) ∧ ((hList Γ vT).filter fun h =>
    match Γ.g.field h with | .quark _ => true | _ => false) = [a]
  oc : ∀ (k : Kin nf), k.pdf = none → ∀ R : MomentumRouting Γ, openChain (Term.base k R) = some (a :: hs)

/-- **[P4.h13.y23a]** The numerator [G.37.E28] of a chain without gluons. -/
theorem quarkDISNumerator_nil (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ) {a b : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (hoc : openChain t = some (a :: hs)) (hgr : gluonReps (Γ := Γ) = [])
    (hb : Γ.g.pair ((a :: hs).getLast (by simp)) = b) :
    quarkDISNumerator t H η d =
      1 / ((Nat.factorial Γ.g.nV : ℂ) * (Nat.factorial Γ.g.nH : ℂ)) * (1 / (4 * Real.pi : ℂ)) *
        (-1 : ℂ) ^ closedFermionLoops (Γ := Γ) * quarkContraction t a b
          ((-(photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).1) • flatMatD H d
              (chainLineD t H η .metric (a :: hs) []) +
            (photonSplit d (momentum 1) t.kin.q t.kin.Q t.kin.i).2 •
              flatMatD H d ((chainLineD t H η .metric (a :: hs) []).map
                fun u => (u.1, u.2.map (photonSub Γ.g.nH)))) := by
  have hch : (((gluonReps (Γ := Γ)).map fun h => (gluonTermsD t H η h).map fun x => (h, x)).sections.flatMap
      (chainLineD t H η .metric (a :: hs))) = chainLineD t H η .metric (a :: hs) [] := by
    simp only [hgr, List.map_nil, List.sections, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [← hch, ← hb]
  unfold quarkDISNumerator
  rw [hoc]
  rfl

/-- **[P4.h13.y24]** The numerator [G.37.E28] of a relabelled graph without gluons. -/
theorem numerator_line_unrelabel {f : Fin nf} {a b : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (W : LineGraph Γ f a b hs)
    (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (r : Fin Γ.g.nH → Option (LineRes Γ)) (r' : Fin (Γ.relabel σV σH).g.nH → Option (LineRes (Γ.relabel σV σH)))
    (hres : ResRel ((Term.base k R.unrelabel).withRes r) ((Term.base k R).withRes r'))
    (H : HardSplit (Γ.relabel σV σH)) (η : ℝ) (d : ℂ) :
    quarkDISNumerator ((Term.base k R).withRes r') H η d =
      quarkDISNumerator ((Term.base k R.unrelabel).withRes r) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η d := by
  obtain ⟨vT, hvT, h1⟩ := W.one
  have hoc0 := W.oc k hk R.unrelabel
  have hoc : openChain ((Term.base k R.unrelabel).withRes r) = some (a :: hs) := hoc0
  have hoc' : openChain ((Term.base k R).withRes r') = some (σH a :: hs.map σH) :=
    openChain_unrelabel k R hvT h1 (fun v g => W.slots v _) hoc0
  have g0 : gluonReps (Γ := Γ) = [] := gluonReps_eq_nil W.noGluon
  have g0' : gluonReps (Γ := Γ.relabel σV σH) = [] := gluonReps_eq_nil fun h => W.noGluon (σH.symm h)
  have hcl := closedFermionLoops_relabel_of_acyclic σV σH
    (acyclic_relabel (σV := σV) (σH := σH) (fun v g => W.slots v (.quark g)) W.acyc) W.acyc
  have hE := chainElemsD_res_unrelabel ((Term.base k R.unrelabel).withRes r) ((Term.base k R).withRes r') rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hres H η .metric a hs
  have hch : chainLineD ((Term.base k R).withRes r') H η .metric (σH a :: hs.map σH) [] =
      chainLineD ((Term.base k R.unrelabel).withRes r) ⟨H.dir, H.loops, H.lsq, H.extra⟩ η .metric (a :: hs) [] := by
    have hE' := congrArg (fun l : List (List (Chain.FTerm (Fin 4 → ℂ))) => fsmul (1 : ℂ) (l.foldr fmul fone)) hE
    unfold chainLineD
    simp only [List.map_nil, List.prod_nil]
    exact hE'
  have hlast : (Γ.relabel σV σH).g.pair ((σH a :: hs.map σH).getLast (by simp)) =
      σH (Γ.g.pair ((a :: hs).getLast (by simp))) := by
    have e : (σH a :: hs.map σH).getLast (by simp) = σH ((a :: hs).getLast (by simp)) :=
      List.getLast_map (f := σH) (l := a :: hs) (by simp)
    exact (congrArg (Γ.relabel σV σH).g.pair e).trans (relabel_pair _ σV σH _)
  have hcon := quarkContraction_unrelabel (σV := σV) (σH := σH) ((Term.base k R.unrelabel).withRes r)
    ((Term.base k R).withRes r') rfl W.noOp W.noEik (fun v g => W.slots v g) W.fix W.sym a
    (Γ.g.pair ((a :: hs).getLast (by simp)))
  rw [quarkDISNumerator_nil _ H η d hoc' g0' hlast, quarkDISNumerator_nil _ _ η d hoc g0 rfl, hcl, hcon]
  erw [hch]
  rfl

/-! ### The external point and the endpoint value -/

/-- **[P4.h13.y25]** The external point [G.37.E25] of a relabelled graph. -/
theorem externalPoint_relabel (R : MomentumRouting (Γ.relabel σV σH)) (q : LC) {a b : Fin Γ.g.nH} {L : FullLoop Γ}
    (hT : ∀ h, Γ.g.kind (Γ.g.vtx h) = .target ↔ h = a ∨ h = b) (ha : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true)
    (hb : Γ.side (Γ.g.vtx (Γ.g.pair b)) = false) (h : PartonicEval.externalPoint R.unrelabel q = some (a, b, L)) :
    PartonicEval.externalPoint R q = some (σH a, σH b, L) := by
  obtain ⟨k, hk, hLk⟩ : ∃ k, (List.finRange Γ.g.loops).find? (fun k =>
      R.unrelabel.loopCoeff a k == 1 || R.unrelabel.loopCoeff a k == -1) = some k ∧
      L = pinExternal R.unrelabel q (momentum 1) a k fun _ => ⟨0, 0, 0⟩ := by
    have h' := h
    simp only [PartonicEval.externalPoint, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq, Prod.mk.injEq] at h'
    obtain ⟨x, -, y, -, k, hk, rfl, -, e⟩ := h'
    exact ⟨k, hk, e.symm⟩
  have hTr : ∀ h, (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx h) = .target ↔ h = σH a ∨ h = σH b := by
    intro h
    obtain ⟨h, rfl⟩ := σH.surjective h
    have e : (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH h)) = Γ.g.kind (Γ.g.vtx h) := by
      rw [relabel_vtx, relabel_kind]
    rw [e]
    exact (hT h).trans (or_congr σH.injective.eq_iff.symm σH.injective.eq_iff.symm)
  have h2 := externalPoint_unique R q hTr
    (by erw [relabel_pair, relabel_vtx, relabel_side]; exact ha)
    (by erw [relabel_pair, relabel_vtx, relabel_side]; exact hb) hk
  rw [h2, hLk]
  rfl

/-- **[P4.h13.y26]** The endpoint value [G.37.E32] of a relabelled graph without a loop, residue rules included. -/
theorem disEndpoint_tree_unrelabel {f : Fin nf} {a b : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (W : LineGraph Γ f a b hs)
    (D : DimReg) (k : Kin nf) (hk : k.pdf = none) (R : MomentumRouting (Γ.relabel σV σH))
    (r : Fin Γ.g.nH → Option (LineRes Γ)) (r' : Fin (Γ.relabel σV σH).g.nH → Option (LineRes (Γ.relabel σV σH)))
    (hres : ResRel ((Term.base k R.unrelabel).withRes r) ((Term.base k R).withRes r'))
    (htree : hardShape R.unrelabel = .tree) (L : FullLoop Γ) (ε : ℂ) :
    disEndpoint D ((Term.base k R).withRes r') L ε = disEndpoint D ((Term.base k R.unrelabel).withRes r) L ε := by
  have hc : ctCoeff ((Term.base k R).withRes r') ε = ctCoeff ((Term.base k R.unrelabel).withRes r) ε :=
    ctCoeff_relabel _ σV σH ((Term.base k R).withRes r') ((Term.base k R.unrelabel).withRes r) rfl ε
  have ho : ctOrderSum (Γ := Γ.relabel σV σH) = ctOrderSum (Γ := Γ) := ctOrderSum_relabel ..
  have hg : (Γ.relabel σV σH).g.gPower = Γ.g.gPower := CutGraph.gPower_relabel ..
  have hs1 : hardShape ((Term.base k R.unrelabel).withRes r).route = .tree := htree
  have hs2 : hardShape ((Term.base k R).withRes r').route = .tree := (hardShape_unrelabel R).trans htree
  unfold disEndpoint
  rw [hc, ho, hg, hs1, hs2]
  exact congrArg (oneParticleCut k.Q) (congrArg (ctCoeff ((Term.base k R.unrelabel).withRes r) ε *
    FR.couplingFactor k.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) * ·)
      (numerator_line_unrelabel W k hk R r r' hres ⟨0, L, 0, false⟩ 0 (4 - 2 * ε)))

/-! ### The residue term -/

/-- **[P4.h13.y27]** The outgoing quark half-edges off the target, as in [GE.E27q]. -/
def outQ (Γ : CutGraph nf) (h : Fin Γ.g.nH) : Bool :=
  (match Γ.g.field h with | .quark _ => true | _ => false) &&
    !(Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)

/-- **[P4.h13.y27]** The test of the second line of a pair [GE.E27q]. -/
def sameQ (R : MomentumRouting Γ) (c u : Fin Γ.g.nH) : Bool :=
  !Canon.isCut Γ u && R.qCoeff u == R.qCoeff c &&
    (List.finRange Γ.g.loops).all fun j => R.loopCoeff u j == R.loopCoeff c j

/-- **[P4.h13.y27a]** Pairs from two filters of a list, along a bijection. -/
theorem pairs_perm {α β : Type*} (σ : α → β) {l : List β} {l' : List α} (h : l.Perm (l'.map σ))
    (p c : β → Bool) (s : β → β → Bool) (p' c' : α → Bool) (s' : α → α → Bool) (hp : ∀ a, p (σ a) = p' a)
    (hc : ∀ a, c (σ a) = c' a) (hs : ∀ a b, s (σ a) (σ b) = s' a b) :
    (((l.filter p).filter c).flatMap fun x => ((l.filter p).filter (s x)).map fun u => (x, u)).Perm
      ((((l'.filter p').filter c').flatMap fun x => ((l'.filter p').filter (s' x)).map fun u => (x, u)).map
        (Prod.map σ σ)) := by
  have F : ∀ {m : List β} {m' : List α}, m.Perm (m'.map σ) → ∀ (q : β → Bool) (q' : α → Bool),
      (∀ a, q (σ a) = q' a) → (m.filter q).Perm ((m'.filter q').map σ) := by
    intro m m' hm q q' hq
    have h2 := hm.filter q
    rw [List.filter_map] at h2
    rwa [show q ∘ σ = q' from funext hq] at h2
  have h1 := F h p p' hp
  rw [List.map_flatMap]
  refine ((F h1 c c' hc).flatMap_right _).trans ?_
  rw [List.flatMap_map]
  refine List.Perm.flatMap_left _ fun x _ => ?_
  refine ((F h1 (s (σ x)) (s' x) (hs x)).map _).trans ?_
  rw [List.map_map, List.map_map]
  exact .refl _

/-- **[P4.h13.y28]** The struck lines [GE.E27q] of a relabelled graph, up to the order. -/
theorem struckLines_relabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) (hg : Γ.g.gPower = 2) :
    (struckLines (Term.base k R)).Perm ((struckLines (Term.base k R.unrelabel)).map (Prod.map σH σH)) := by
  have hg' : (Γ.relabel σV σH).g.gPower = 2 := (CutGraph.gPower_relabel ..).trans hg
  have hfin : (List.finRange (Γ.relabel σV σH).g.nH).Perm ((List.finRange Γ.g.nH).map σH) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_finRange _) ((List.nodup_finRange _).map σH.injective)).mpr
    intro h
    obtain ⟨a, rfl⟩ := σH.surjective h
    exact iff_of_true (List.mem_finRange _) (List.mem_map_of_mem (List.mem_finRange _))
  have hO : ∀ h, outQ (Γ.relabel σV σH) (σH h) = outQ Γ h := by
    intro h
    unfold outQ
    rw [relabel_field, relabel_pair, relabel_vtx, relabel_vtx, relabel_kind, relabel_kind]
  have hS : ∀ c h, sameQ R (σH c) (σH h) = sameQ R.unrelabel c h := by
    intro c h
    unfold sameQ
    rw [isCut_relabel]
    rfl
  have P := pairs_perm (β := Fin (Γ.relabel σV σH).g.nH) σH hfin (outQ (Γ.relabel σV σH)) (Canon.isCut (Γ.relabel σV σH))
    (sameQ R) (outQ Γ) (Canon.isCut Γ) (sameQ R.unrelabel) hO (isCut_relabel Γ σV σH) hS
  unfold struckLines
  rw [if_pos hg, if_pos hg']
  exact P

/-- **[P4.h13.y28a]** The residue rules of a struck pair [GE.E27r]. -/
abbrev resPair (Γ : CutGraph nf) (c u : Fin Γ.g.nH) : Fin Γ.g.nH → Option (LineRes Γ) :=
  fun h => if h = c then some .cut else if h = u then some .prop else none

/-- **[P4.h13.y29]** The struck lines read off from the residue term [GE.E27r]. -/
theorem struckLines_of_struckCt (t : Term Γ) {c u : Fin Γ.g.nH} (huc : u ≠ c)
    (h : struckCt t = some (t.withRes (resPair Γ c u))) :
    struckLines t = [(c, u)] := by
  unfold struckCt at h
  split at h
  · rename_i c' u' hs
    dsimp only at h
    split_ifs at h with hif
    have hr := congrArg Term.res (Option.some.inj h)
    have h1 : (if c = c' then some LineRes.cut else if c = u' then some .prop else none) =
        (some .cut : Option (LineRes Γ)) := (congrFun hr c).trans (if_pos rfl)
    have h2 : (if u = c' then some LineRes.cut else if u = u' then some .prop else none) =
        (some .prop : Option (LineRes Γ)) := (congrFun hr u).trans ((if_neg huc).trans (if_pos rfl))
    have hc : c = c' := by
      by_contra hne
      rw [if_neg hne] at h1
      by_cases e : c = u'
      · rw [if_pos e] at h1; cases h1
      · rw [if_neg e] at h1; cases h1
    subst hc
    rw [if_neg huc] at h2
    have hu : u = u' := by
      by_contra hne
      rw [if_neg hne] at h2
      cases h2
    rw [hs, hu]
  · cases h

/-- **[P4.h13.y30]** The residue term [GE.E27r] of a relabelled graph. -/
theorem struckCt_relabel (k : Kin nf) (R : MomentumRouting (Γ.relabel σV σH)) (hg : Γ.g.gPower = 2) {c u : Fin Γ.g.nH}
    (huc : u ≠ c) (h : struckCt (Term.base k R.unrelabel) = some ((Term.base k R.unrelabel).withRes (resPair Γ c u))) :
    struckCt (Term.base k R) = some ((Term.base k R).withRes
      (resPair (Γ.relabel σV σH) (σH c) (σH u))) := by
  have hs := struckLines_of_struckCt _ huc h
  have hs' : struckLines (Term.base k R) = [(σH c, σH u)] := by
    have hp := struckLines_relabel k R hg
    rw [hs] at hp
    exact List.perm_singleton.1 hp
  unfold struckCt at h ⊢
  rw [hs] at h
  rw [hs']
  dsimp only at h ⊢
  by_cases hif : ((Γ.g.vtx c == Γ.g.vtx (Γ.g.pair u) &&
      (match Γ.g.kind (Γ.g.vtx c) with | .ctQuark _ _ => true | _ => false)) ||
        (Γ.g.vtx u == Γ.g.vtx (Γ.g.pair c) &&
          (match Γ.g.kind (Γ.g.vtx u) with | .ctQuark _ _ => true | _ => false))) = true
  · refine if_pos ?_
    rw [relabel_pair, relabel_pair, relabel_vtx, relabel_vtx, relabel_vtx, relabel_vtx, relabel_kind, relabel_kind]
    have e : ∀ x y : Fin Γ.g.nV, (σV x == σV y) = (x == y) := fun x y => by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, σV.injective.eq_iff]
    refine Eq.trans ?_ hif
    exact congrArg₂ (fun p q => (p && _) || (q && _)) (e _ _) (e _ _)
  · have h' := (if_neg hif).symm.trans h
    cases h'

/-! ### The values -/

/-- **[P4.h13.y31.all]** A labelling of a line graph without insertion: the endpoint value for every routing decides. -/
theorem disOneLoop_line_relabel_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) {f : Fin th.nf} {Γ : CutGraph th.nf}
    {a b e : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (W : LineGraph Γ f a b hs) (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ}
    (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {v : ℂ}
    (E : ∀ R : MomentumRouting Γ, ∃ L : FullLoop Γ, PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L) ∧
      externalInsertion R = false ∧ (∀ t : Term Γ, t.route = R → onShellInsertion t = false) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos) L ε = partonicTreeDelta Γ v)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    disOneLoop th radialDimReg ct (.quark f) (Γ.relabel σV σH) sf Q μ ε = partonicTreeDelta (Γ.relabel σV σH) v := by
  obtain ⟨R, hR⟩ := exists_routing_relabel W.dis.wf W.pos W.src (Canon.hasCutWilson_eq_false_of_isDIS W.dis.1) σV σH
  obtain ⟨L, hL, hext, hon, htree, hv⟩ := E R.unrelabel
  have hon' : ∀ t : Term (Γ.relabel σV σH), t.route = R → onShellInsertion t = false := by
    rintro t rfl
    exact (onShellInsertion_unrelabel_term t).trans (hon _ rfl)
  rw [disOneLoop_one_all sf ct f hR (W.dis.relabel σV σH) ((partonicTreeLegs_relabel (.quark f) σV σH).2 W.legs)
    ((externalInsertion_unrelabel R).trans hext) hon' (cutReps_relabel_singleton hcut) μ hQ ε
    (externalPoint_relabel R _ W.tgt W.sa W.sb hL)]
  exact (disEndpoint_tree_unrelabel W radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos).kin rfl R (fun _ => none)
    (fun _ => none) (fun _ => .inr (.inr ⟨rfl, rfl⟩)) htree L ε).trans hv

/-- **[P4.h13.y31]** A labelling of a line graph without insertion: the endpoint value for every routing decides. -/
theorem disOneLoop_line_relabel {th : QCDTheory} (ct : CounterTerms th.nf) {f : Fin th.nf} {Γ : CutGraph th.nf}
    {a b e : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (W : LineGraph Γ f a b hs) (hcut : cutReps (Γ := Γ) = [e]) {Q : ℝ}
    (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {v : ℂ}
    (E : ∀ R : MomentumRouting Γ, ∃ L : FullLoop Γ, PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L) ∧
      externalInsertion R = false ∧ (∀ t : Term Γ, t.route = R → onShellInsertion t = false) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg (disTerm th ct R .F2 Q μ 1 hQ one_pos) L ε = partonicTreeDelta Γ v)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    disOneLoop th radialDimReg ct (.quark f) (Γ.relabel σV σH) .F2 Q μ ε = partonicTreeDelta (Γ.relabel σV σH) v :=
  disOneLoop_line_relabel_all .F2 ct W hcut μ hQ ε E σV σH

/-- **[P4.h13.y32.all]** The same for a cut-line counterterm: half the endpoint value of the residue term. -/
theorem disOneLoop_cutLine_relabel_all (sf : StructFn) {th : QCDTheory} (ct : CounterTerms th.nf) {f : Fin th.nf} {Γ : CutGraph th.nf}
    (hG : th.gaugeParam = 1) (hg : Γ.g.gPower = 2) {a b e c u : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (W : LineGraph Γ f a b hs) (hcut : cutReps (Γ := Γ) = [e]) (huc : u ≠ c) {Q : ℝ}
    (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {v : ℂ}
    (S : ∀ t : Term Γ, struckCt t = some (t.withRes (resPair Γ c u)))
    (E : ∀ R : MomentumRouting Γ, ∃ L : FullLoop Γ, PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L) ∧
      externalInsertion R = false ∧ (∀ t : Term Γ, t.route = R → onShellInsertion t = true) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg ((disTerm th ct R sf Q μ 1 hQ one_pos).withRes
        (resPair Γ c u)) L ε = partonicTreeDelta Γ v)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    disOneLoop th radialDimReg ct (.quark f) (Γ.relabel σV σH) sf Q μ ε =
      partonicTreeDelta (Γ.relabel σV σH) (1 / 2 * v) := by
  obtain ⟨R, hR⟩ := exists_routing_relabel W.dis.wf W.pos W.src (Canon.hasCutWilson_eq_false_of_isDIS W.dis.1) σV σH
  obtain ⟨L, hL, hext, hon, htree, hv⟩ := E R.unrelabel
  have hon' : ∀ t : Term (Γ.relabel σV σH), t.route = R → onShellInsertion t = true := by
    rintro t rfl
    exact (onShellInsertion_unrelabel_term t).trans (hon _ rfl)
  refine disOneLoop_cutCt_all sf ct f hR (W.dis.relabel σV σH) ((partonicTreeLegs_relabel (.quark f) σV σH).2 W.legs)
    ((externalInsertion_unrelabel R).trans hext) hon' hG (cutReps_relabel_singleton hcut) μ hQ ε
    (externalPoint_relabel R _ W.tgt W.sa W.sb hL)
    (struckCt_relabel (disTerm th ct R sf Q μ 1 hQ one_pos).kin R hg huc (S _)) ?_
  refine (disEndpoint_tree_unrelabel W radialDimReg (disTerm th ct R sf Q μ 1 hQ one_pos).kin rfl R
    (resPair Γ c u) (resPair (Γ.relabel σV σH) (σH c) (σH u)) (fun h => ?_) htree L ε).trans hv
  by_cases h1 : h = c
  · exact .inl ⟨if_pos (congrArg σH h1), if_pos h1⟩
  · have h1' : σH h ≠ σH c := fun e => h1 (σH.injective e)
    by_cases h2 : h = u
    · exact .inr (.inl ⟨(if_neg h1').trans (if_pos (congrArg σH h2)), (if_neg h1).trans (if_pos h2)⟩)
    · exact .inr (.inr ⟨(if_neg h1').trans (if_neg fun e => h2 (σH.injective e)), (if_neg h1).trans (if_neg h2)⟩)

/-- **[P4.h13.y32]** The same for a cut-line counterterm: half the endpoint value of the residue term. -/
theorem disOneLoop_cutLine_relabel {th : QCDTheory} (ct : CounterTerms th.nf) {f : Fin th.nf} {Γ : CutGraph th.nf}
    (hG : th.gaugeParam = 1) (hg : Γ.g.gPower = 2) {a b e c u : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)}
    (W : LineGraph Γ f a b hs) (hcut : cutReps (Γ := Γ) = [e]) (huc : u ≠ c) {Q : ℝ}
    (μ : ℝ) (hQ : 0 < Q) (ε : ℂ) {v : ℂ}
    (S : ∀ t : Term Γ, struckCt t = some (t.withRes (resPair Γ c u)))
    (E : ∀ R : MomentumRouting Γ, ∃ L : FullLoop Γ, PartonicEval.externalPoint R (photonMom 1 0 1 Q) = some (a, b, L) ∧
      externalInsertion R = false ∧ (∀ t : Term Γ, t.route = R → onShellInsertion t = true) ∧ hardShape R = .tree ∧
      disEndpoint radialDimReg ((disTerm th ct R .F2 Q μ 1 hQ one_pos).withRes
        (resPair Γ c u)) L ε = partonicTreeDelta Γ v)
    (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH)) :
    disOneLoop th radialDimReg ct (.quark f) (Γ.relabel σV σH) .F2 Q μ ε =
      partonicTreeDelta (Γ.relabel σV σH) (1 / 2 * v) :=
  disOneLoop_cutLine_relabel_all .F2 ct hG hg W hcut huc μ hQ ε S E σV σH

/-! ### The four graphs -/

/-- **[P4.h13.y33]** The `ctCurrent` graphs are line graphs. -/
theorem line_ctCurrent (f : Fin nf) : LineGraph (ctCurrentLeft f) f 0 1 [2, 4] ∧ LineGraph (ctCurrentRight f) f 0 1 [2, 4] := by
  have d1 : (ctCurrentLeft f).IsDIS := ((Set.Finite.mem_toFinset _).1 (ctCurrentLeft_mem_disGraphs f)).1
  have d2 : (ctCurrentRight f).IsDIS := ((Set.Finite.mem_toFinset _).1 (ctCurrentRight_mem_disGraphs f)).1
  constructor
  all_goals
    refine
      { dis := by first | exact d1 | exact d2
        pos := Nat.zero_lt_succ 2
        src := by simp [qSource, Fin.sum_univ_succ]
        legs := legs_of (a := 0) (b := 1) (by simp (config := {decide := true}) [List.finRange_succ]) rfl rfl rfl rfl
        tgt := fun h => by fin_cases h <;> simp
        sa := rfl
        sb := rfl
        noGluon := fun h => by fin_cases h <;> simp
        noOp := fun v => by fin_cases v <;> rfl
        noEik := fun v => by fin_cases v <;> simp
        slots := fun v g => filter_length_le_one _ _ (by
          fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ]) g
        fix := fun h => by fin_cases h <;> simp
        sym := fun σ h => by
          unfold pairColorFactor
          fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
        acyc := fun h => by
          fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
            List.finRange_succ, List.filter]
        one := ⟨0, fun v => by fin_cases v <;> simp, by
          simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
        oc := fun k hk R => by
          simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
            findField, List.finRange_succ, List.find?, List.filter, hk] }

/-- **[P4.h13.y34]** The cut-line `ctQuark` graphs are line graphs. -/
theorem line_ctCut (f : Fin nf) : LineGraph (ctCutLeft f) f 0 1 [2, 6, 4] ∧ LineGraph (ctCutRightG f) f 0 1 [2, 6, 4] := by
  constructor
  all_goals
    refine
      { dis := by first | exact ctCutLeft_isDIS f | exact ctCutRightG_isDIS f
        pos := Nat.zero_lt_succ 3
        src := by simp [qSource, Fin.sum_univ_succ]
        legs := legs_of (a := 0) (b := 1) (by simp (config := {decide := true}) [List.finRange_succ]) rfl rfl rfl rfl
        tgt := fun h => by fin_cases h <;> simp
        sa := rfl
        sb := rfl
        noGluon := fun h => by fin_cases h <;> simp
        noOp := fun v => by fin_cases v <;> rfl
        noEik := fun v => by fin_cases v <;> simp
        slots := fun v g => filter_length_le_one _ _ (by
          fin_cases v <;> simp (config := {decide := true}) [hList, List.finRange_succ]) g
        fix := fun h => by fin_cases h <;> simp
        sym := fun σ h => by
          unfold pairColorFactor
          fin_cases h <;> simp <;> split_ifs <;> simp_all [eq_comm]
        acyc := fun h => by
          fin_cases h <;> simp (config := {decide := true}) [walkQuark, nextQuark, findField, hList,
            List.finRange_succ, List.filter]
        one := ⟨0, fun v => by fin_cases v <;> simp, by
          simp (config := {decide := true}) [hList, List.finRange_succ, List.filter]⟩
        oc := fun k hk R => by
          simp (config := {decide := true}) [openChain, Term.base, hList, walkQuark, nextQuark,
            findField, List.finRange_succ, List.find?, List.filter, hk] }

/-- **[P4.h13.y35.all]** Every labelling of the two `ctCurrent` graphs has the value `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrent_relabel_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ)
    (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f)) :
    disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε =
      partonicTreeDelta Γ (bornWeight sf * (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2)) := by
  rcases hΓ with hΓ | hΓ <;> obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  · refine disOneLoop_line_relabel_all sf ct (line_ctCurrent f).1 (e := 2)
      (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]) μ hQ ε (fun R => ?_) σV σH
    obtain ⟨L, hL, -, -, hext, hon, htree, hv⟩ := endpoint_ctCurrentLeft_all th ct f μ hQ h1 sf R
    exact ⟨L, hL, hext, hon, htree, hv⟩
  · refine disOneLoop_line_relabel_all sf ct (line_ctCurrent f).2 (e := 2)
      (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]) μ hQ ε (fun R => ?_) σV σH
    obtain ⟨L, hL, -, -, hext, hon, htree, hv⟩ := endpoint_ctCurrentRight_all th ct f μ hQ h1 sf R
    exact ⟨L, hL, hext, hon, htree, hv⟩

/-- **[P4.h13.y35]** Every labelling of the two `ctCurrent` graphs has the value `ct(ctCurrent f 1) ×` Born. -/
theorem disOneLoop_ctCurrent_relabel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) {Q : ℝ} (μ : ℝ)
    (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (ctCurrentLeft f) ∨ Γ ∈ labellings (ctCurrentRight f)) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      partonicTreeDelta Γ (ct (.ctCurrent f 1) ε * (th.charge f : ℂ) ^ 2) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_ctCurrent_relabel_all .F2 th ct f μ hQ h1 hΓ

/-- **[P4.h13.y36.all]** Every labelling of the two cut-line `ctQuark` graphs has the value `−½ ct(ctQuark f 1) ×` Born. -/
theorem disOneLoop_ctCut_relabel_all (sf : StructFn) (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (ctCutLeft f) ∨ Γ ∈ labellings (ctCutRightG f)) :
    disOneLoop th radialDimReg ct (.quark f) Γ sf Q μ ε =
      partonicTreeDelta Γ (1 / 2 * (bornWeight sf * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2))) := by
  rcases hΓ with hΓ | hΓ <;> obtain ⟨σV, σH, rfl⟩ := exists_relabel_of_mem hΓ
  · refine disOneLoop_cutLine_relabel_all sf ct hG (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
      (line_ctCut f).1 (e := 6) (c := 6) (u := 2)
      (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]) (by simp) μ hQ ε
      (fun t => struckCt_ctCutLeft f t) (fun R => ?_) σV σH
    obtain ⟨L, hL, -, -, hext, hon, htree, hv⟩ := endpoint_ctCutLeft_all th ct f μ hQ h1 sf R
    exact ⟨L, hL, hext, hon, htree, hv⟩
  · refine disOneLoop_cutLine_relabel_all sf ct hG (by simp [FGraph.gPower, Fin.sum_univ_succ, VertexKind.gPower])
      (line_ctCut f).2 (e := 2) (c := 2) (u := 6)
      (by simp (config := {decide := true}) [cutReps, Canon.isCut, List.finRange_succ]) (by simp) μ hQ ε
      (fun t => struckCt_ctCutRightG f t (coeff_two_six_ctCutRightG th f t.route).1 (coeff_two_six_ctCutRightG th f t.route).2)
      (fun R => ?_) σV σH
    obtain ⟨L, hL, -, -, hext, hon, htree, hv⟩ := endpoint_ctCutRight_all th ct f μ hQ h1 sf R
    exact ⟨L, hL, hext, hon, htree, hv⟩

/-- **[P4.h13.y36]** Every labelling of the two cut-line `ctQuark` graphs has the value `−½ ct(ctQuark f 1) ×` Born. -/
theorem disOneLoop_ctCut_relabel (th : QCDTheory) (ct : CounterTerms th.nf) (f : Fin th.nf) (hG : th.gaugeParam = 1)
    {Q : ℝ} (μ : ℝ) (hQ : 0 < Q) {ε : ℂ} (h1 : ‖ε‖ < 1) {Γ : CutGraph th.nf}
    (hΓ : Γ ∈ labellings (ctCutLeft f) ∨ Γ ∈ labellings (ctCutRightG f)) :
    disOneLoop th radialDimReg ct (.quark f) Γ .F2 Q μ ε =
      partonicTreeDelta Γ (1 / 2 * (ct (.ctQuark f 1) ε * -(th.charge f : ℂ) ^ 2)) := by
  simpa only [bornWeight_F2, one_mul] using disOneLoop_ctCut_relabel_all .F2 th ct f hG μ hQ h1 hΓ

end DISFact.HardKernelReal
