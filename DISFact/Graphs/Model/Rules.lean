import DISFact.Graphs.Model.SMChecks
import DISFact.Graphs.Graph

/-!
# Chapter 3 — Feynman rules keyed by vertex kind (Agent N, interface for G's `GraphExpr`)

The rules of `DISFact/Graphs/Model/SM.lean` (generated from the UFO) and the Q-H1 counterterm
rules, keyed by `VertexKind nf` for the evaluator `GE.termEval`/`GE.termEvalD` (Agent G, PR #14).

**Slots.** A rule of kind `k` has its slots in the order `slotKinds k` (the UFO particle order).
Slot `i` carries the Lorentz slot `x i`, the momentum `p i` and the adjoint label `a i`; the
evaluator matches slots to half-edges by `Γ.g.field h` (for equal species, e.g. the gluons of
`ggg`, any assignment may be used: the full vertex is Bose symmetric).
* **All-outgoing** (UFO standard, decision Q-UFO, project lead 2026-12-03): every slot's species
  and momentum are those *leaving* the vertex. `.quark f` (UFO `q`) is the slot where the quark
  leaves along the fermion flow (the `ψ̄` end, row index of `Γ(μ,2,1)` and `T(a,2,1)`),
  `.antiquark f` (UFO `q~`) the slot where it enters (the `ψ` end).
* With G's half-edge convention (`Γ.g.field h` = species leaving `vtx h`, `Term.vertexMom h`
  flowing out of `vtx h`) slots match half-edges **by equal species**, and `p i = +vertexMom h`.
* Changed 2026-12-03 (lead review of PR #15): previously documented as incoming
  (`.quark f` = quark entering, `p i = −vertexMom h`). No Lean statement changed; the
  orientation is checked by the Ward identity of the generated rules
  (`scripts/oracle/ward_from_lean.py`: outgoing passes, incoming fails).
* The photon of `current f` and `ctCurrent f j` is external (`VertexKind.signature`); its Lorentz
  slot is the separate argument `xγ`.

**Side of the cut** (`left = true` is left, as `CutGraph.side`). Right of the cut the coupling is
complex conjugated (Q4); for the counterterms the coefficient `ct` is not conjugated (Q-N1).
Lorentz tensors, old → new (B148 (A), project lead 2026-12-27): "real for real momenta and slots, so
unchanged" → real, but the derivative vertices `ggg` and `ghost` are odd in the momenta. The slots
carry the physical outgoing momenta on both sides, and a momentum that leaves a vertex enters its
mirror vertex, so the conjugated rule at `−p` is minus the rule at `p`. In general a vertex is `iL`
left and `−iL` right of the cut: every right rule is minus the left one ([N.R3d], [N.R3e]).

**Kinds without a rule here** (`none`): the counterterms other than `ctQuark`, `ctCurrent`
(no decision yet), `eikonalG` (Wilson line: `eikonalVertex`, `eikonalColor`, `eikonalProp` in
`Model/SM.lean`, colour along the Wilson line), `pdfOp`, `target`.
-/

namespace DISFact

namespace Model.SM

open Complex

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- **[N.R1] Slot species of a vertex kind**, in the order of the rule's slots (UFO particle
order). -/
def slotKinds {nf : ℕ} : VertexKind nf → Option (List (FieldKind nf))
  | .qqg f => some [.antiquark f, .quark f, .gluon]
  | .current f => some [.antiquark f, .quark f]
  | .ctQuark f _ => some [.antiquark f, .quark f]
  | .ctCurrent f _ => some [.antiquark f, .quark f]
  | .ggg => some [.gluon, .gluon, .gluon]
  | .gggg => some [.gluon, .gluon, .gluon, .gluon]
  | .ghost => some [.ghost, .antighost, .gluon]
  | _ => none

/-- **[N.R1]** The slot species agree with the field signature of the vertex kind
([G.7] `VertexKind.signature`). -/
theorem slotKinds_signature {nf : ℕ} (k : VertexKind nf) (l : List (FieldKind nf))
    (h : slotKinds k = some l) : k.signature = some (l : Multiset (FieldKind nf)) := by
  cases k <;> simp only [slotKinds, reduceCtorEq, Option.some.injEq] at h <;> subst h <;>
    simp only [VertexKind.signature, Multiset.insert_eq_cons, Option.some.injEq] <;>
    first | rfl | exact Multiset.cons_swap _ _ _

/-- **[N.R2] Fermion-line vertex rules**, keyed by vertex kind: the line element (vertex factor
along the fermion flow) and its colour matrix as a function of the slots' adjoint labels.
* `qqg f`: UFO `+i g_s γ^μ T^a` ([N.K1]), gluon slot `2`;
* `current f`: `+i e Q_f γ^μ` (Q4, charge from the theory; agrees with the UFO photon vertex,
  [N.R4]), photon slot `xγ`;
* `ctQuark f j`: `+i ct p̸`, `p = p 1` the momentum of the quark leaving through slot `.quark f`,
  i.e. the momentum along the fermion flow (the same on both sides of a two-point insertion);
* `ctCurrent f j`: `+i e Q_f ct γ^μ`, photon slot `xγ` (Q-H1; no bare-coupling factor `μ^{2ε}`, B20).
`ct` is the counterterm coefficient (G's `Kin.ct`), `G = g_s`, `ee = e`. -/
noncomputable def lineRule (th : QCDTheory) (G ee : ℝ) (ct : ℂ) (left : Bool)
    (k : VertexKind th.nf) (x p : ℕ → V) (xγ : V) :
    Option (Chain.LineElem V × ((ℕ → Adj) → Matrix (Fin 3) (Fin 3) ℂ)) :=
  match k with
  | .qqg _ => some (qqg left G ee (fun i => x i), fun a => qqg_color (fun i => a i))
  | .current f => some (Chain.LineElem.vertex left (I * ee * th.charge f) xγ, fun _ => 1)
  | .ctQuark _ _ => some (ctQuark left ct (p 1), fun _ => 1)
  | .ctCurrent f _ => some (ctCurrent left ee (th.charge f) ct xγ, fun _ => 1)
  | _ => none

/-- **[N.R3a]** Right of the cut the bosonic couplings are conjugated (Q4): the `ggg` and ghost
coupling `−g_s` is real, the `gggg` coupling `i g_s²` changes sign. The real coupling does not mean
that the `ggg` and ghost rules are the same on both sides: old → new, they get the factor `−1` of
their momentum factor in [N.R3] (B148 (A), project lead 2026-12-27). -/
theorem star_GC_10 (G ee : ℝ) : star (GC_10 G ee) = GC_10 G ee := by
  simp [GC_10, conj_ofReal]

/-- **[N.R3a]** `conj(i g_s²) = −i g_s²`. -/
theorem star_GC_12 (G ee : ℝ) : star (GC_12 G ee) = -GC_12 G ee := by
  simp [GC_12, conj_I, ← ofReal_pow, conj_ofReal]

/-- **[N.R3] Bosonic vertex rules**, keyed by vertex kind: the generated UFO vertices
([N.K3]–[N.K5]), complex conjugated right of the cut. Right of the cut, old → new (B148 (A), project
lead 2026-12-27): `ggg` and `ghost` unchanged, `gggg` with a sign → all three with the factor `−1`.
For `gggg` it is the conjugated coupling ([N.R3a]); for `ggg` and `ghost` the coupling is real and
the sign comes from the one power of momentum (`p` is the physical outgoing momentum on both sides).
Slots `0, 1, 2(, 3)` in the order `slotKinds`. -/
noncomputable def bosonRule (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool) {nf : ℕ}
    (k : VertexKind nf) (a : ℕ → Adj) (x p : ℕ → V) : Option ℂ :=
  match k with
  | .ggg => some ((if left then 1 else -1) *
      ggg g G ee (fun i => a i) (fun i => x i) (fun i => p i))
  | .ghost => some ((if left then 1 else -1) *
      ghost g G ee (fun i => a i) (fun i => x i) (fun i => p i))
  | .gggg => some ((if left then 1 else -1) *
      gggg g G ee (fun i => a i) (fun i => x i) (fun i => p i))
  | _ => none

/-- **[N.R3]** Right of the cut `gggg` is the UFO vertex with `i g_s²` replaced by its conjugate
`−i g_s²`. -/
theorem bosonRule_gggg_right (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) {nf : ℕ} (a : ℕ → Adj)
    (x p : ℕ → V) :
    bosonRule g G ee false (VertexKind.gggg (nf := nf)) a x p =
      some (gggg g G ee (fun i => a i) (fun i => x i) (fun i => p i) *
        (star (GC_12 G ee) / GC_12 G ee)) ∨ G = 0 := by
  by_cases hG : G = 0
  · exact Or.inr hG
  · left
    have h : GC_12 G ee ≠ 0 := by simp [GC_12, hG]
    rw [star_GC_12, neg_div, div_self h]
    simp [bosonRule]

/-- **[N.R3d] Every bosonic rule right of the cut is minus the left rule** (B148 (A)), with the same
slots and physical outgoing momenta: `iL` left, `−iL` right. -/
theorem bosonRule_right_eq_neg (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) {nf : ℕ}
    (k : VertexKind nf) (a : ℕ → Adj) (x p : ℕ → V) :
    bosonRule g G ee false k a x p = (bosonRule g G ee true k a x p).map Neg.neg := by
  cases k <;> simp [bosonRule]

/-- **[N.R4] The current vertex agrees with the UFO photon vertex**: for a flavour of charge
`−1/3` (resp. `2/3`) the line element of `current f` is the UFO `d~ d a` (resp. `u~ u a`)
vertex with the photon in slot `2`. -/
theorem lineRule_current (th : QCDTheory) (G ee : ℝ) (ct : ℂ) (left : Bool) (f : Fin th.nf)
    (x p : ℕ → V) (xγ : V) :
    (th.charge f = -1 / 3 → (lineRule th G ee ct left (.current f) x p xγ).map Prod.fst =
      some (qqaDown left G ee ![x 0, x 1, xγ])) ∧
    (th.charge f = 2 / 3 → (lineRule th G ee ct left (.current f) x p xγ).map Prod.fst =
      some (qqaUp left G ee ![x 0, x 1, xγ])) := by
  constructor <;> intro hQ <;>
    simp [lineRule, qqaDown, qqaUp, V_71, V_132, qqaDown_coupling, qqaUp_coupling, hQ]

/-- **[N.R3c] Colour part of the bosonic vertex rules** (B85 (A), project lead 2026-12-21): the UFO
colour structure `f(1,2,3)` of `V_36` (`ggg`) on the slots' adjoint labels, slots in the order
`slotKinds`. `none` for the ghost vertex (ghost graphs stay outside the `d`-dimensional evaluator,
[GE.CZ2.h1]), `gggg` (three colour structures) and the fermion-line kinds. -/
noncomputable def bosonColor {nf : ℕ} (k : VertexKind nf) : Option ((ℕ → Adj) → ℂ) :=
  match k with
  | .ggg => some fun a => SU3.su3.structConst (a 0) (a 1) (a 2)
  | _ => none

/-- **[N.R3c]** The `ggg` rule is the coupling times the colour part [N.R3c] times `VVV1`;
old → new: with the factor `−1` right of the cut (B148 (A), project lead 2026-12-27). -/
theorem bosonRule_ggg (g : LinearMap.BilinForm ℂ V) (G ee : ℝ) (left : Bool) {nf : ℕ}
    (a : ℕ → Adj) (x p : ℕ → V) :
    bosonRule g G ee left (VertexKind.ggg (nf := nf)) a x p =
      some ((if left then 1 else -1) * (GC_10 G ee * SU3.su3.structConst (a 0) (a 1) (a 2) *
        VVV1 g (fun i => x i) (fun i => p i))) := rfl

end Model.SM

end DISFact
