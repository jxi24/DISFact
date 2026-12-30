import DISFact.Graphs.GraphExpr

/-!
# [G.38] Lorentz contractions for the single-endpoint gluon operator (#288, N2)

The inputs are local terms on the vertex and propagator sides of each internal
gluon half-edge. A metric identifies two half-edge indices. Each resulting
component is a closed index loop or an open path between two ends. The scalar
coefficient and the replacements for the quark-chain slots stay separate.
See NOTES/design-gluon-pdf.md §8. Nothing here changes the production evaluator.
-/

namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** A linear end or a replacement for a quark-chain slot. -/
abbrev GluonNetLine := List (Chain.FTerm (Fin 4 → ℂ))

/-- **[G.38]** Contracted scalar and symbolic slots, indexed by the gluon
half-edge at each quark–gluon vertex. The chain supplies its own coupling. -/
structure GluonNetResult (Γ : CutGraph nf) where
  /-- Local coefficients, closed index loops and scalar paths. -/
  coeff : ℂ
  /-- The replacement for each chain slot, absent off the chain. -/
  slot : Fin Γ.g.nH → Option GluonNetLine

/-- **[G.38]** One cubic contribution, specifying the metric pair and
the remaining half-edge with its vector end. -/
abbrev GluonNetCubic (Γ : CutGraph nf) :=
  ℂ × (Fin Γ.g.nH × Fin Γ.g.nH) × Fin Γ.g.nH × GEnd

/-- **[G.38]** Cubic terms in supplied slot order. The difference of two
[GE.E21f] lines retains the regulated part of both outgoing vertex momenta.
B148 gives the opposite derivative-vertex sign on the right of the cut. -/
noncomputable def gggTermsAt (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (a b c : Fin Γ.g.nH) : List (GluonNetCubic Γ) :=
  let g : ℂ := ((4 * Real.pi : ℝ) : ℂ)
  let γ := if Γ.side v then -g else g
  let diff := fun i j => GEnd.lin (vtxLine t H i ++ fsmul (-1) (vtxLine t H j))
  [(γ, (a, b), c, diff a b), (γ, (a, c), b, diff c a), (γ, (b, c), a, diff b c)]

/-- **[G.38]** Read the cubic vertex with the same slots as its colour factor. -/
noncomputable def gggTermsD (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV) :
    List (GluonNetCubic Γ) :=
  let slot := slotHE Γ v [.gluon, .gluon, .gluon]
  match slot 0, slot 1, slot 2 with
  | some a, some b, some c => gggTermsAt t H v a b c
  | _, _, _ => []

/-- **[G.38]** The metric pairs and remaining slots occur in UFO order. -/
theorem gggTermsD_slots (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (a b c : Fin Γ.g.nH)
    (ha : slotHE Γ v [.gluon, .gluon, .gluon] 0 = some a)
    (hb : slotHE Γ v [.gluon, .gluon, .gluon] 1 = some b)
    (hc : slotHE Γ v [.gluon, .gluon, .gluon] 2 = some c) :
    (gggTermsD t H v).map (fun x => (x.2.1, x.2.2.1)) =
      [((a, b), c), ((a, c), b), ((b, c), a)] := by
  simp [gggTermsD, ha, hb, hc, gggTermsAt]

namespace GluonNet

variable {n : ℕ}

/-- **[G.38]** A terminal index hits a vector or the Dirac word at that slot. -/
inductive End where
  | vec (u : GluonNetLine)
  | slot

/-- **[G.38]** Connections supplied by one local term on one side of the net. -/
structure Piece (n : ℕ) where
  /-- Overall scalar. -/
  coeff : ℂ
  /-- Metric pairs of Lorentz labels. -/
  ties : List (Fin n × Fin n)
  /-- Unpaired ends at the indicated slots. -/
  ends : List (Fin n × End)

/-- **[G.38]** Interpret a propagator or operator numerator. A metric
must identify both indices. A linear term must specify both vectors. -/
def pair? (a b : Fin n) (x : ℂ × GEnd × GEnd) : Option (Piece n) :=
  match x with
  | (c, .label, .label) => some ⟨c, [(a,b)], []⟩
  | (c, .lin u, .lin v) => some ⟨c, [], [(a, .vec u), (b, .vec v)]⟩
  | _ => none

/-- **[G.38]** One metric and one momentum in a cubic term. -/
def cubic? (x : GluonNetCubic Γ) : Option (Piece Γ.g.nH) :=
  match x with
  | (c, ab, h, .lin u) => some ⟨c, [ab], [(h, .vec u)]⟩
  | _ => none

/-- **[G.38]** The half-edges used by a local term, counting multiplicity. -/
def ports (p : Piece n) : List (Fin n) :=
  p.ties.flatMap (fun x => [x.1, x.2]) ++ p.ends.map Prod.fst

/-- **[G.38]** Check one use per internal gluon half-edge on each side. -/
def covers (hs : List (Fin n)) (ps : List (Piece n)) : Bool :=
  let used := ps.flatMap ports
  used.length == hs.length && hs.all fun h => used.count h == 1

/-- **[G.38]** Merge the classes of the endpoints of each metric.
The surviving representative is a half-edge, hence a valid fresh label
for each distinct slot-to-slot path. -/
def components (ties : List (Fin n × Fin n)) : Fin n → Fin n :=
  ties.foldl (fun (r : Fin n → Fin n) e =>
    let a := r e.1
    let b := r e.2
    fun h => if r h = b then a else r h) id
/-- **[G.38]** A metric identifies its two ports permanently, even if a
later merge changes the name of their component. -/
theorem components_tie (ts : List (Fin n × Fin n)) {i j : Fin n} (h : (i,j) ∈ ts) :
    components ts i = components ts j := by
  induction ts using List.reverseRecOn with
  | nil => simp at h
  | append_singleton ts x ih =>
    simp only [components, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [List.mem_append, List.mem_singleton] at h
    rcases h with h | rfl
    · unfold components at ih
      rw [ih h]
    · simp

/-- **[G.38]** Every function constant on metric links factors through
the representative map. This rules out accidental component mergers. -/
theorem components_factor {α : Type*} (ts : List (Fin n × Fin n)) (f : Fin n → α)
    (hf : ∀ x ∈ ts, f x.1 = f x.2) (i : Fin n) :
    f (components ts i) = f i := by
  induction ts using List.reverseRecOn generalizing i with
  | nil => rfl
  | append_singleton ts x ih =>
    have H := ih (fun y hy => hf y (List.mem_append_left _ hy))
    have hx := hf x (by simp)
    simp only [components, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change f (if components ts i = components ts x.2 then components ts x.1
      else components ts i) = f i -- fold over the last tie
    split
    · next he => exact (H _).trans (hx.trans ((H _).symm.trans
        ((congrArg f he.symm).trans (H _))))
    · exact H _

/-- **[G.38]** The partition is invariant under arbitrary reordering,
reversal and duplication of links, up to the given half-edge permutation.
The two lists need only generate the same connections. -/
theorem components_relabel (ts us : List (Fin n × Fin n)) (e : Equiv.Perm (Fin n))
    (forward : ∀ x ∈ ts, components us (e x.1) = components us (e x.2))
    (backward : ∀ x ∈ us, components ts (e.symm x.1) = components ts (e.symm x.2))
    (i j : Fin n) :
    components us (e i) = components us (e j) ↔ components ts i = components ts j := by
  have F := components_factor ts (fun a => components us (e a)) forward
  have B := components_factor us (fun a => components ts (e.symm a)) backward
  constructor
  · intro h
    simpa only [Equiv.symm_apply_apply] using
      ((B (e i)).symm.trans ((congrArg (fun a => components ts (e.symm a)) h).trans (B (e j))))
  · intro h
    exact (F i).symm.trans ((congrArg (fun a => components us (e a)) h).trans (F j))
/-- **[G.38]** Reordering a relabelled list of metric links leaves the
partition unchanged, with no assumptions on the order of traversal. -/
theorem components_perm (ts us : List (Fin n × Fin n)) (e : Equiv.Perm (Fin n))
    (p : us.Perm (ts.map fun x => (e x.1, e x.2))) (i j : Fin n) :
    components us (e i) = components us (e j) ↔ components ts i = components ts j := by
  apply components_relabel ts us e _ _ i j
  · intro x hx
    exact components_tie us (p.mem_iff.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩))
  · intro x hx
    obtain ⟨⟨a,b⟩, hab, rfl⟩ := List.mem_map.mp (p.mem_iff.mp hx)
    simpa only [Equiv.symm_apply_apply] using components_tie ts hab



/-- **[G.38]** Scalar product of two linear ends in the extra-dimensional
split. Retain the full product for each path, including powers of lsq
when there is more than one scalar path. -/
noncomputable def scalar? (lsq : ℝ) (u v : GluonNetLine) : Option ℂ := do
  let mut z : ℂ := 0
  for (a, x) in u do
    for (b, y) in v do
      let s : ℂ ← match x, y with
        | [.vec p], [.vec q] => some (DiracModel4.g p q)
        | [.lT], [.lT] => some (lsq : ℂ)
        | [.lT], [.vec _] | [.vec _], [.lT] => some 0
        | _, _ => none
      z := z + a * b * s
  return z

/-- **[G.38]** Consume a connected component. The two-sided incidence
test ensures degree two at every half-edge. A component with no ends
is therefore a single cycle, contributing one factor of d. -/
noncomputable def consume? (lsq : ℝ) (d : ℂ) (r : Fin Γ.g.nH)
    (out : GluonNetResult Γ) (ends : List (Fin Γ.g.nH × End)) :
    Option (GluonNetResult Γ) := do
  match ends with
  | [] => return { out with coeff := out.coeff * d }
  | [(_, .vec u), (_, .vec v)] =>
    let s ← scalar? lsq u v
    return { out with coeff := out.coeff * s }
  | [(h, .slot), (_, .vec u)] | [(_, .vec u), (h, .slot)] =>
    return { out with slot := Function.update out.slot h (some u) }
  | [(h, .slot), (k, .slot)] =>
    let u : GluonNetLine := [(1, [.idx r.val])]
    return { out with slot := Function.update (Function.update out.slot h (some u)) k (some u) }
  | _ => none

/-- **[G.38]** Contract one choice of local terms. Reject incomplete or
multiply assigned indices rather than dropping their factors. -/
noncomputable def contract? (H : HardSplit Γ) (d : ℂ) (hs : List (Fin Γ.g.nH))
    (vertex line : List (Piece Γ.g.nH)) : Option (GluonNetResult Γ) := do
  guard (hs.eraseDups.length == hs.length && covers hs vertex && covers hs line)
  let allPieces := vertex ++ line
  let rep := components (allPieces.flatMap Piece.ties)
  let ends := allPieces.flatMap Piece.ends
  let init : GluonNetResult Γ := ⟨(allPieces.map Piece.coeff).prod, fun _ => none⟩
  (hs.map rep).eraseDups.foldlM (fun acc r =>
    consume? H.lsq d r acc (ends.filter fun e => rep e.1 == r)) init

/-- **[G.38]** At a quark vertex leave a symbolic slot. At a Wilson
vertex insert n with its oriented coupling, separately from the eikonal
propagators. Other gluon vertices must be covered by explicit choices. -/
noncomputable def fixedVertex (Γ : CutGraph nf) (h : Fin Γ.g.nH) :
    List (Piece Γ.g.nH) :=
  let v := Γ.g.vtx h
  match Γ.g.kind v with
  | .qqg _ => [⟨1, [], [(h, .slot)]⟩]
  | .eikonalG =>
    let c := Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ))
    [⟨c, [], [(h, .vec [(1, [.vec (cvec wilsonDir)])])]⟩]
  | _ => []

/-- **[G.38]** The target supplies a covariant basis slot at the
non-target half-edge. The unamputated leg carries no propagator. -/
noncomputable def targetEnd (Γ : CutGraph nf) (μT : Fin Γ.g.nH → Fin 4)
    (h : Fin Γ.g.nH) : List (Piece Γ.g.nH) :=
  let k := Γ.g.pair h
  if Γ.g.kind (Γ.g.vtx k) == .target then
    [⟨1, [], [(h, .vec [(1, [.vec (Chain.basisSlot (μT k))])])]⟩]
  else []

end GluonNet

open GluonNet in
/-- **[G.38]** All Lorentz contractions of the supplied operator terms
at its two gluon half-edges. The supported scope is the extra-dimensional
split and configurations with zero regulated direction. The angular average
of mixed scalar and Dirac factors is outside this interface. -/
noncomputable def gluonNetChoices? (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (μT : Fin Γ.g.nH → Fin 4) (hL hR : Fin Γ.g.nH)
    (op : List (ℂ × GEnd × GEnd)) : Option (List (GluonNetResult Γ)) := do
  guard (H.extra || (List.finRange Γ.g.loops).all fun i => H.dir i == 0)
  let hs := (List.finRange Γ.g.nH).filter fun h =>
    Γ.g.field h == .gluon && !(Γ.g.kind (Γ.g.vtx h) == .target)
  let fixedV := hs.flatMap (fixedVertex Γ)
  let fixedL := hs.flatMap (targetEnd Γ μT)
  let vs := (List.finRange Γ.g.nV).filter fun v => Γ.g.kind v == .ggg
  let cubic ← vs.mapM fun v => (gggTermsD t H v).mapM fun x => cubic? (Γ := Γ) x
  let ops ← op.mapM (pair? hL hR)
  let lines ← (innerGluonReps (Γ := Γ)).mapM fun h =>
    (gluonTermsD t H η h).mapM (pair? h (Γ.g.pair h))
  let vertices := (ops :: cubic).sections
  let props := lines.sections
  (vertices.flatMap fun v => props.map fun l => (v, l)).mapM fun x =>
    contract? H d hs (fixedV ++ x.1) (fixedL ++ x.2)

/-- **[G.38]** The list of contractions for a supported gluon-PDF
configuration. Use `gluonNetChoices?` to distinguish out-of-scope inputs
from a vanishing sum. -/
noncomputable def gluonNetChoices (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (μT : Fin Γ.g.nH → Fin 4) (hL hR : Fin Γ.g.nH)
    (op : List (ℂ × GEnd × GEnd)) : List (GluonNetResult Γ) :=
  (gluonNetChoices? t H η d μT hL hR op).getD []

namespace GluonNet

/-- **[G.38]** A local test of a cubic numerator. The metric labels
are unordered, the last half-edge carries a word, and the test extends
linearly to the terms in that word. -/
abbrev Probe (n : ℕ) :=
  Fin n → Fin n → Fin n → List (Chain.Atom (Fin 4 → ℂ)) → ℂ

/-- **[G.38]** Probe one vector end, sorting the symmetric metric pair. -/
noncomputable def probeLine {n : ℕ} (φ : Probe n) (a b c : Fin n) (u : GluonNetLine) : ℂ :=
  (u.map fun x => x.1 * φ (min a b) (max a b) c x.2).sum

/-- **[G.38]** The difference of vertex momenta is a difference of
probe values, also when the two regulated coefficients are distinct. -/
theorem probeLine_diff (t : Term Γ) (H : HardSplit Γ) (φ : Probe Γ.g.nH)
    (a b c i j : Fin Γ.g.nH) :
    probeLine φ a b c (vtxLine t H i ++ fsmul (-1) (vtxLine t H j)) =
      probeLine φ a b c (vtxLine t H i) - probeLine φ a b c (vtxLine t H j) := by
  simp [probeLine, vtxLine, fsmul]
  <;> ring

/-- **[G.38]** Colour-weighted cubic vertex paired with a local test.
No condition on the rest of the graph enters this definition. -/
noncomputable def probeCubic (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (σ : Fin Γ.g.nH → Model.SM.Adj) (φ : Probe Γ.g.nH) (a b c : Fin Γ.g.nH) : ℂ :=
  SU3.su3.structConst (σ a) (σ b) (σ c) *
    ((gggTermsAt t H v a b c).map fun x =>
      match x with
      | (γ, (i, j), k, .lin u) => γ * probeLine φ i j k u
      | _ => 0).sum

/-- **[G.38]** Reversing the two labels of a metric does not change a probe. -/
theorem probeLine_swap {n : ℕ} (φ : Probe n) (a b c : Fin n) (u : GluonNetLine) :
    probeLine φ a b c u = probeLine φ b a c u := by
  unfold probeLine
  rw [min_comm a b, max_comm a b]

/-- **[G.38]** Cyclically rotating the three half-edges permutes the three
terms of the colour-weighted cubic rule. -/
theorem probeCubic_rotate (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (σ : Fin Γ.g.nH → Model.SM.Adj) (φ : Probe Γ.g.nH) (a b c : Fin Γ.g.nH) :
    probeCubic t H v σ φ a b c = probeCubic t H v σ φ b c a := by
  simp only [probeCubic, gggTermsAt, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, probeLine_diff]
  rw [SU3.su3.structConst_cyclic (σ a) (σ b) (σ c)]
  simp only [probeLine_swap φ b a, probeLine_swap φ c a]
  ring

/-- **[G.38]** Exchanging the first two slots reverses the sign of both
the colour tensor and the Lorentz sum. Together with cyclic rotation
this checks all six orders against arbitrary local linear tests. -/
theorem probeCubic_swap (t : Term Γ) (H : HardSplit Γ) (v : Fin Γ.g.nV)
    (σ : Fin Γ.g.nH → Model.SM.Adj) (φ : Probe Γ.g.nH) (a b c : Fin Γ.g.nH) :
    probeCubic t H v σ φ a b c = probeCubic t H v σ φ b a c := by
  simp only [probeCubic, gggTermsAt, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, probeLine_diff]
  rw [SU3.su3.structConst_swap (σ a) (σ b) (σ c)]
  simp only [probeLine_swap φ b a]
  ring

end GluonNet

end DISFact.GE
