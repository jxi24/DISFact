import DISFact.Assembly.PartnerIdentity

/-!
# Routing and tree shape of the counterterm handbags ([R.15a.3.p2j], B61 step 1)

The routing [GE.7] of the four counterterm handbags [R.15a.3.c1]–[R.15a.3.c4] is the canonical
routing avoiding their region union [RG.D8], its hard shape [GE.E27g] is `.tree`, and the base term
is not an on-shell insertion [GE.E27b].

The facts are closed computations, as in [GE.E33ab], except that the graphs carry a free flavor
`f : Fin nf` (with `nf` free). `decide` refuses goals with free variables, and the elaborator's
`whnf` does not finish these reductions; the kernel does, since the computations never inspect `f`.
The command `kernel_rfl_theorem` below adds a theorem `∀ xs, a = b` with proof `fun xs => rfl`,
checked by the kernel only (what `decide +kernel` does for closed goals). The one place where the
region condition [RG.D7] enumerates `Fin nf` (the photon-vertex clause) is replaced by an
equivalent Boolean clause first ([R.15a.3.p2j.h5]).
-/

namespace DISFact

open Lean Elab Command Meta in
/-- **[R.15a.3.p2j.h4]** `kernel_rfl_theorem n : ∀ xs, a = b` adds the theorem `n` with proof
`fun xs => rfl`, checked by the kernel (not by the elaborator's `whnf`). The statement may
quantify over variables, unlike `decide +kernel`. -/
elab "kernel_rfl_theorem " id:ident " : " t:term : command => do
  let name := (← getCurrNamespace) ++ id.getId
  liftTermElabM do
    let ty ← Term.elabTerm t none
    Term.synthesizeSyntheticMVarsNoPostponing
    let ty ← instantiateMVars ty
    if ty.hasMVar then throwError "kernel_rfl_theorem: the statement has metavariables"
    let pf ← forallTelescope ty fun xs b => do
      let some (_, lhs, _) := b.eq? | throwError "kernel_rfl_theorem: not an equation"
      mkLambdaFVars xs (← mkEqRefl lhs)
    addDecl (.thmDecl { name, levelParams := [], type := ty, value := pf })

variable {nf : ℕ}

namespace CutGraph

variable (Γ : CutGraph nf)

/-- **[R.15a.3.p2j.h5]** The region condition [RG.4] with the photon-vertex clause as a Boolean
test on each vertex (no enumeration of the flavors). -/
def RegionB (A : Finset (Fin Γ.g.nV)) : Prop :=
  (∀ v, Γ.g.kind v = .target → v ∈ A) ∧
    (∀ v, (Γ.g.kind v).photonFlavor.isSome = true → v ∉ A) ∧
    Γ.g.InducedConnected A ∧ Γ.g.InducedConnected Aᶜ ∧
    (∀ s, (Γ.attachments A s).Nonempty) ∧
    (∀ s, ∀ h ∈ Γ.attachments A s, isParton (Γ.g.field h)) ∧
    (∀ s, ∀ h ∈ Γ.attachments A s, ∀ h' ∈ Γ.attachments A s,
      isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h') ∧
    (∀ s, ∀ h ∈ Γ.attachments A s, isQuarkLike (Γ.g.field h) → ¬ Γ.IsCut h) ∧
    (∀ s, ∀ h ∈ Γ.targetLegs s, ∀ h' ∈ Γ.targetLegs s,
      isQuarkLike (Γ.g.field h) → isQuarkLike (Γ.g.field h') → h = h') ∧
    (∀ s, ∀ h ∈ Γ.targetLegs s, ¬ isGhostLike (Γ.g.field h))

set_option synthInstance.maxSize 512 in
/-- **[R.15a.3.p2j.h6]** [R.15a.3.p2j.h5] is decidable. -/
instance (A : Finset (Fin Γ.g.nV)) : Decidable (Γ.RegionB A) := by
  unfold RegionB; infer_instance

/-- **[R.15a.3.p2j.h7]** [R.15a.3.p2j.h5] is the region condition. -/
theorem isRegion_iff_regionB (A : Finset (Fin Γ.g.nV)) : Γ.IsRegion A ↔ Γ.RegionB A := by
  constructor
  · intro h
    refine ⟨h.1, fun v hv => ?_, h.3, h.4, h.5, h.6, h.7, h.8, h.9, h.10⟩
    obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp hv
    exact h.2 v f hf
  · rintro ⟨a, b, c, d, e, f, g, i, j, l⟩
    exact ⟨a, fun v f' hf => b v (by rw [hf]; rfl), c, d, e, f, g, i, j, l⟩

/-- **[R.15a.3.p2j.h8]** The region union [RG.D8] through [R.15a.3.p2j.h5]. -/
theorem regionUnion_eq_filter_regionB :
    Γ.regionUnion = Finset.univ.filter fun v => ∃ A : Finset (Fin Γ.g.nV), Γ.RegionB A ∧ v ∈ A := by
  unfold regionUnion
  refine Finset.filter_congr fun v _ => ?_
  simp only [isRegion_iff_regionB]

end CutGraph

/-- **[R.15a.3.p2j.h9]** A rational matrix with a nonzero entry has positive rank. -/
theorem Matrix.rank_pos_of_entry_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℚ) (i : Fin m)
    (j : Fin n) (h : A i j ≠ 0) : 0 < A.rank := by
  rw [Nat.pos_iff_ne_zero, Matrix.rank, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
  intro h0
  apply h
  have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

namespace GE

/-- **[R.15a.3.p2j.h10]** The on-shell test [GE.E27b] reads a term only through its routing. -/
theorem onShellInsertion_eq_base {Γ : CutGraph nf} (t : Term Γ) :
    onShellInsertion t = onShellInsertion (Term.base t.kin t.route) := rfl

/-- **[R.15a.3.p2j.h11] Routing and tree shape from closed computations**: a one-loop graph
without cut Wilson line, whose region union is `S` and whose canonical routing avoiding `S` has
no hard direction, a nonzero loop coefficient on the target half-edge `⟨0, h0⟩`, and no on-shell
insertion, has that routing [GE.7], hard shape `.tree` [GE.E27g], and no on-shell insertion. -/
theorem routing_tree_of (Γ : CutGraph nf) (S : Finset (Fin Γ.g.nV))
    (hW : Canon.hasCutWilson Γ = false) (hU : Γ.regionUnion = S) (hL : Γ.g.loops = 1)
    (h0 : 0 < Γ.g.nH) (hT : Γ.g.kind (Γ.g.vtx ⟨0, h0⟩) = .target)
    (hK : (canonicalRoutingAvoiding Γ S).map (fun R => (hardDirs R).isEmpty &&
      (List.finRange Γ.g.loops).all fun j => R.loopCoeff ⟨0, h0⟩ j != 0) = some true)
    (hO : ∀ k, (canonicalRoutingAvoiding Γ S).map
      (fun R => onShellInsertion (Term.base k R)) = some false) :
    ∃ R, routing Γ = some R ∧ hardShape R = .tree ∧
      ∀ t : Term Γ, t.route = R → onShellInsertion t = false := by
  cases hc : canonicalRoutingAvoiding Γ S with
  | none => rw [hc] at hK; cases hK
  | some R =>
    rw [hc] at hK hO
    simp only [Option.map_some, Option.some.injEq, Bool.and_eq_true, List.isEmpty_iff,
      List.all_eq_true, List.mem_finRange, bne_iff_ne, ne_eq] at hK hO
    obtain ⟨hD, hC⟩ := hK
    refine ⟨R, ?_, ?_, fun t ht => ?_⟩
    · unfold routing
      simp only [hW, hU, hc, Bool.false_eq_true, ↓reduceIte]
    · unfold hardShape
      rw [hD]
      simp only
      rw [ite_eq_left_iff]
      intro hne
      exfalso
      apply hne
      have j0 : Fin Γ.g.loops := ⟨0, by rw [hL]; norm_num⟩
      have hpos := Matrix.rank_pos_of_entry_ne (targetRows R) ⟨0, h0⟩ j0 (by
        simp only [targetRows, hT, ite_true]
        exact_mod_cast hC j0 trivial)
      have hle := Matrix.rank_le_width (targetRows R)
      omega
    · rw [onShellInsertion_eq_base, ht]
      exact hO t.kin

open Filter Topology in
/-- **[R.15a.3.p2j.h16] The dim-reg value of a tree DIS graph** ([GE.17], [GE.15d]): when the
routing is `R`, of tree shape, with no on-shell insertion, the value of the graph expression
[GE.19] is the counterterm coefficient times the coupling factor times the `η → 0⁺` limit of the
integral of [GE.E29] (no hard direction). -/
theorem evalD_disExpr_of_tree {th : QCDTheory} (D : DimReg) (ct : CounterTerms th.nf)
    (T : TargetSubgraph th.nf) {Γ : CutGraph th.nf} (i : StructFn) (x Q μ : ℝ)
    {R : MomentumRouting Γ} (hR : routing Γ = some R) (hS : hardShape R = .tree)
    (hO : ∀ t : Term Γ, t.route = R → onShellInsertion t = false) (ε : ℂ) :
    evalD D (disExpr th ct T Γ i x Q μ) ε =
      ctCoeff { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R } ε *
        FR.couplingFactor μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
        limUnder (𝓝[>] (0 : ℝ)) fun η : ℝ =>
          ∫ ℓ : LoopMomenta Γ,
            termEvalDAt { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }
              false 0 0 ℓ η ε
            ∂pinMeasure (pinPlus
              { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R }) := by
  rw [disExpr, hR]
  simp only
  rw [evalD_single, termEvalD_of_pdfCt_none _ _ rfl, one_smul]
  set t : Term Γ := { Term.base (disKin th ct T i x Q μ) R with uvSub := uvSubsOf R } with ht
  have hO' : onShellInsertion t = false := hO t rfl
  have hS' : hardShape t.route = .tree := hS
  have hP : t.pdfCt = none := rfl
  unfold termEvalDBare
  rw [hP, hO', hS']
  simp only [Option.isSome_none, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
  rfl

end GE

namespace CtGraphs

open DISFact.GE

kernel_rfl_theorem regionB_ctCurrentLeft_k : ∀ (nf : ℕ) (f : Fin nf),
  (Finset.univ.filter fun v => ∃ A : Finset (Fin 3),
    (ctCurrentLeft f).RegionB A ∧ v ∈ A) = ({0} : Finset (Fin 3))

kernel_rfl_theorem route_ctCurrentLeft_k : ∀ (nf : ℕ) (f : Fin nf),
  (canonicalRoutingAvoiding (ctCurrentLeft f) {0}).map (fun R => (hardDirs R).isEmpty &&
      (List.finRange (ctCurrentLeft f).g.loops).all fun j =>
        R.loopCoeff ⟨0, Nat.zero_lt_succ 5⟩ j != 0) = some true

kernel_rfl_theorem onShell_ctCurrentLeft_k : ∀ (nf : ℕ) (f : Fin nf) (k : Kin nf),
  (canonicalRoutingAvoiding (ctCurrentLeft f) {0}).map
    (fun R => onShellInsertion (Term.base k R)) = some false

/-- **[R.15a.3.p2j.h12]** The routing of [R.15a.3.c1]: tree shape, no on-shell insertion. -/
theorem routing_ctCurrentLeft (f : Fin nf) :
    ∃ R, routing (ctCurrentLeft f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctCurrentLeft f), t.route = R → onShellInsertion t = false :=
  routing_tree_of _ {0} rfl
    (by rw [CutGraph.regionUnion_eq_filter_regionB]; exact regionB_ctCurrentLeft_k nf f)
    (by simp [FGraph.loops]) (Nat.zero_lt_succ 5) rfl (route_ctCurrentLeft_k nf f)
    (onShell_ctCurrentLeft_k nf f)

kernel_rfl_theorem regionB_ctCurrentRight_k : ∀ (nf : ℕ) (f : Fin nf),
  (Finset.univ.filter fun v => ∃ A : Finset (Fin 3),
    (ctCurrentRight f).RegionB A ∧ v ∈ A) = ({0} : Finset (Fin 3))

kernel_rfl_theorem route_ctCurrentRight_k : ∀ (nf : ℕ) (f : Fin nf),
  (canonicalRoutingAvoiding (ctCurrentRight f) {0}).map (fun R => (hardDirs R).isEmpty &&
      (List.finRange (ctCurrentRight f).g.loops).all fun j =>
        R.loopCoeff ⟨0, Nat.zero_lt_succ 5⟩ j != 0) = some true

kernel_rfl_theorem onShell_ctCurrentRight_k : ∀ (nf : ℕ) (f : Fin nf) (k : Kin nf),
  (canonicalRoutingAvoiding (ctCurrentRight f) {0}).map
    (fun R => onShellInsertion (Term.base k R)) = some false

/-- **[R.15a.3.p2j.h13]** The routing of [R.15a.3.c2]: tree shape, no on-shell insertion. -/
theorem routing_ctCurrentRight (f : Fin nf) :
    ∃ R, routing (ctCurrentRight f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctCurrentRight f), t.route = R → onShellInsertion t = false :=
  routing_tree_of _ {0} rfl
    (by rw [CutGraph.regionUnion_eq_filter_regionB]; exact regionB_ctCurrentRight_k nf f)
    (by simp [FGraph.loops]) (Nat.zero_lt_succ 5) rfl (route_ctCurrentRight_k nf f)
    (onShell_ctCurrentRight_k nf f)

kernel_rfl_theorem regionB_ctQuarkLeft_k : ∀ (nf : ℕ) (f : Fin nf),
  (Finset.univ.filter fun v => ∃ A : Finset (Fin 4),
    (ctQuarkLeft f).RegionB A ∧ v ∈ A) = ({0, 3} : Finset (Fin 4))

kernel_rfl_theorem route_ctQuarkLeft_k : ∀ (nf : ℕ) (f : Fin nf),
  (canonicalRoutingAvoiding (ctQuarkLeft f) {0, 3}).map (fun R => (hardDirs R).isEmpty &&
      (List.finRange (ctQuarkLeft f).g.loops).all fun j =>
        R.loopCoeff ⟨0, Nat.zero_lt_succ 7⟩ j != 0) = some true

kernel_rfl_theorem onShell_ctQuarkLeft_k : ∀ (nf : ℕ) (f : Fin nf) (k : Kin nf),
  (canonicalRoutingAvoiding (ctQuarkLeft f) {0, 3}).map
    (fun R => onShellInsertion (Term.base k R)) = some false

/-- **[R.15a.3.p2j.h14]** The routing of [R.15a.3.c3]: tree shape, no on-shell insertion. -/
theorem routing_ctQuarkLeft (f : Fin nf) :
    ∃ R, routing (ctQuarkLeft f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctQuarkLeft f), t.route = R → onShellInsertion t = false :=
  routing_tree_of _ {0, 3} rfl
    (by rw [CutGraph.regionUnion_eq_filter_regionB]; exact regionB_ctQuarkLeft_k nf f)
    (by simp [FGraph.loops]) (Nat.zero_lt_succ 7) rfl (route_ctQuarkLeft_k nf f)
    (onShell_ctQuarkLeft_k nf f)

kernel_rfl_theorem regionB_ctQuarkRight_k : ∀ (nf : ℕ) (f : Fin nf),
  (Finset.univ.filter fun v => ∃ A : Finset (Fin 4),
    (ctQuarkRight f).RegionB A ∧ v ∈ A) = ({0, 3} : Finset (Fin 4))

kernel_rfl_theorem route_ctQuarkRight_k : ∀ (nf : ℕ) (f : Fin nf),
  (canonicalRoutingAvoiding (ctQuarkRight f) {0, 3}).map (fun R => (hardDirs R).isEmpty &&
      (List.finRange (ctQuarkRight f).g.loops).all fun j =>
        R.loopCoeff ⟨0, Nat.zero_lt_succ 7⟩ j != 0) = some true

kernel_rfl_theorem onShell_ctQuarkRight_k : ∀ (nf : ℕ) (f : Fin nf) (k : Kin nf),
  (canonicalRoutingAvoiding (ctQuarkRight f) {0, 3}).map
    (fun R => onShellInsertion (Term.base k R)) = some false

/-- **[R.15a.3.p2j.h15]** The routing of [R.15a.3.c4]: tree shape, no on-shell insertion. -/
theorem routing_ctQuarkRight (f : Fin nf) :
    ∃ R, routing (ctQuarkRight f) = some R ∧ hardShape R = .tree ∧
      ∀ t : Term (ctQuarkRight f), t.route = R → onShellInsertion t = false :=
  routing_tree_of _ {0, 3} rfl
    (by rw [CutGraph.regionUnion_eq_filter_regionB]; exact regionB_ctQuarkRight_k nf f)
    (by simp [FGraph.loops]) (Nat.zero_lt_succ 7) rfl (route_ctQuarkRight_k nf f)
    (onShell_ctQuarkRight_k nf f)

end CtGraphs

end DISFact
