import DISFact.Assembly.HardKernelDelta

/-!
# Reversal of the quark lines of a DIS graph (P4.h13.a)

`CutGraph.rev Γ` has the vertices, half-edges, pairing and sides of `Γ` and the dual field on every half-edge.
* `rev` is an involution of the DIS graphs of a given power of `g_s`, so sums over `disGraphs` can be read on `rev Γ`;
* it exchanges the target legs of a quark and of the antiquark of the same flavour;
* the Born value and the residue agree for the two targets;
* if the order-two values agree graph by graph, `partonicDISOrderTwo` is the same for a quark and an antiquark target, and so is
  the partonic side of P4 at `k = 2`.
The numerical check of the graph-by-graph statement is `scripts/antiquark_reversal.py`.
-/

namespace DISFact

variable {nf : ℕ}

namespace CutGraph

/-- **[P4.h13.a1] The reversed graph:** the dual field on every half-edge, everything else as in `Γ`. -/
abbrev rev (Γ : CutGraph nf) : CutGraph nf :=
  ⟨{ Γ.g with field := fun h => (Γ.g.field h).dual }, Γ.side⟩

/-- **[P4.h13.a1]** Reversing twice gives the graph back. -/
theorem rev_rev (Γ : CutGraph nf) : Γ.rev.rev = Γ := by
  obtain ⟨⟨nV, nH, vtx, kind, pair, hp, field⟩, side⟩ := Γ
  have h : (fun h => ((field h).dual).dual) = field := by
    funext h
    cases field h <;> rfl
  exact congrArg (fun F => (⟨{ nV := nV, nH := nH, vtx := vtx, kind := kind, pair := pair, pair_invol := hp, field := F },
    side⟩ : CutGraph nf)) h

/-- **[P4.h13.a2]** The signature of a vertex other than an operator is the same for the dual fields. -/
theorem signature_map_dual {k : VertexKind nf} (hk : ∀ a, k ≠ .pdfOp a) {sig : Multiset (FieldKind nf)}
    (h : k.signature = some sig) : sig.map FieldKind.dual = sig := by
  cases k <;> simp only [VertexKind.signature, Option.some.injEq, reduceCtorEq] at h
  case pdfOp a => exact absurd rfl (hk a)
  all_goals
    subst h
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, FieldKind.dual] <;>
      exact Multiset.cons_swap _ _ _

/-- **[P4.h13.a2]** Without operator vertices the reversed graph is well formed. -/
theorem wellFormed_rev {Γ : CutGraph nf} (H : Γ.g.WellFormed) (hk : ∀ v a, Γ.g.kind v ≠ .pdfOp a) :
    Γ.rev.g.WellFormed where
  no_external := H.no_external
  dual h := congrArg FieldKind.dual (H.dual h)
  no_target_selfloop := H.no_target_selfloop
  signature v sig hs := by
    refine .inl ?_
    rcases H.signature v sig hs with h | ⟨a, ha, -⟩
    · have e : (Γ.rev.g.halfEdgesAt v).val.map Γ.rev.g.field =
          ((Γ.g.halfEdgesAt v).val.map Γ.g.field).map FieldKind.dual := by
        rw [Multiset.map_map]
        rfl
      rw [e, h]
      exact signature_map_dual (hk v) hs
    · exact absurd ha (hk v a)
  ct_pos := H.ct_pos
  connected := H.connected

/-- **[P4.h13.a2]** The reversed graph of a DIS graph is a DIS graph. -/
theorem IsDIS.rev {Γ : CutGraph nf} (H : Γ.IsDIS) : Γ.rev.IsDIS where
  wf := wellFormed_rev H.wf H.no_pdfOp
  one_target := H.one_target
  currents := H.currents
  no_eikonal := H.no_eikonal
  no_pdfOp := H.no_pdfOp
  cut_ok h hc := by
    have h0 := H.cut_ok h hc
    change cutSpeciesOK false (Γ.g.field h).dual
    revert h0
    cases Γ.g.field h <;> exact id
  target_side := H.target_side
  target_cut := H.target_cut
  photon_reach := H.photon_reach
  no_target_leg X hX := H.no_target_leg X ⟨hX.vertex_ok, hX.connected, hX.target_line, hX.one_line⟩

/-- **[P4.h13.a2]** A graph is DIS exactly when its reversed graph is. -/
theorem isDIS_rev_iff {Γ : CutGraph nf} : Γ.rev.IsDIS ↔ Γ.IsDIS :=
  ⟨fun h => by simpa only [rev_rev] using h.rev, IsDIS.rev⟩

/-- **[P4.h13.a3]** Reversal maps the DIS graphs of power `k` to themselves. -/
theorem rev_mem_disGraphs {k : ℕ} {Γ : CutGraph nf} (h : Γ ∈ disGraphs nf k) : Γ.rev ∈ disGraphs nf k := by
  have h' := (Set.Finite.mem_toFinset _).1 h
  exact (Set.Finite.mem_toFinset _).2 ⟨h'.1.rev, h'.2⟩

/-- **[P4.h13.a3]** A sum over the DIS graphs of power `k`, read on the reversed graphs. -/
theorem sum_disGraphs_rev {M : Type*} [AddCommMonoid M] (k : ℕ) (F : CutGraph nf → M) :
    ∑ Γ ∈ disGraphs nf k, F Γ.rev = ∑ Γ ∈ disGraphs nf k, F Γ :=
  Finset.sum_nbij' rev rev (fun _ h => rev_mem_disGraphs h) (fun _ h => rev_mem_disGraphs h)
    (fun Γ _ => Γ.rev_rev) (fun Γ _ => Γ.rev_rev) fun _ _ => rfl

end CutGraph

/-- **[P4.h13.a4]** Reversal exchanges the target legs [G.37] of a quark and an antiquark of the same flavour. -/
theorem partonicTreeLegs_rev {Γ : CutGraph nf} (f : Fin nf) :
    partonicTreeLegs Γ.rev (.antiquark f) ↔ partonicTreeLegs Γ (.quark f) := by
  have key : ∀ {Δ : CutGraph nf} {a b : Parton nf}, a.toField.dual = b.toField → a.toField = b.toField.dual →
      partonicTreeLegs Δ a → partonicTreeLegs Δ.rev b := by
    intro Δ a b h1 h2 h
    have h' := congrArg (Multiset.map fun p : FieldKind nf × Bool => (p.1.dual, p.2)) h
    unfold partonicTreeLegs
    dsimp only at h' ⊢
    rw [Multiset.map_coe, List.map_map] at h'
    refine h'.trans ?_
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, h1]
  refine ⟨fun h => ?_, key rfl rfl⟩
  have := key (Δ := Γ.rev) (a := .antiquark f) (b := .quark f) rfl rfl h
  rwa [CutGraph.rev_rev] at this

namespace HardKernelAnti

open _root_.DISFact.GE _root_.DISFact.PartonicEval Complex Set Filter Topology MeasureTheory

/-- **[P4.h13.a5]** The Born value [G.37.E7] is the same for the two targets. -/
theorem disTree_rev (th : QCDTheory) (f : Fin th.nf) (Γ : CutGraph th.nf) (i : StructFn) :
    disTree th (.antiquark f) Γ.rev i = disTree th (.quark f) Γ i := by
  classical
  unfold disTree
  by_cases h : Γ.IsDIS ∧ partonicTreeLegs Γ (.quark f)
  · rw [ite_eq_left h, ite_eq_left ⟨h.1.rev, (partonicTreeLegs_rev f).2 h.2⟩]
    rfl
  · rw [ite_eq_right h, ite_eq_right fun h' => h ⟨CutGraph.isDIS_rev_iff.1 h'.1, (partonicTreeLegs_rev f).1 h'.2⟩]

/-- **[P4.h13.a6]** Two families that agree graph by graph through `rev` have the same sums over `disGraphs`. -/
theorem sum_eq_of_rev {k : ℕ} {A B : CutGraph nf → CoeffFn} (h : ∀ Γ ∈ disGraphs nf k, A Γ.rev = B Γ) (g : CoeffFn → ℂ) :
    ∑ Γ ∈ disGraphs nf k, g (A Γ) = ∑ Γ ∈ disGraphs nf k, g (B Γ) := by
  rw [← CutGraph.sum_disGraphs_rev k fun Γ => g (A Γ)]
  exact Finset.sum_congr rfl fun Γ hΓ => by rw [h Γ hΓ]

/-- **[P4.h13.a7]** If the order-two values [G.37.E33] agree graph by graph through `rev`, the order-two partonic coefficient
[G.37.E35] is the same for a quark and an antiquark target. The Born graphs and the residue need no assumption. -/
theorem partonicDISOrderTwo_of_rev (th : QCDTheory) (D : DimReg) (ct : CounterTerms th.nf) (f : Fin th.nf) (i : StructFn)
    (Q μ : ℝ) (ε : ℂ)
    (h : ∀ Γ ∈ disGraphs th.nf 2, disOneLoop th D ct (.antiquark f) Γ.rev i Q μ ε = disOneLoop th D ct (.quark f) Γ i Q μ ε) :
    partonicDISOrderTwo th D ct (.antiquark f) i Q μ ε = partonicDISOrderTwo th D ct (.quark f) i Q μ ε := by
  have h2 : ∀ Γ ∈ disGraphs th.nf 2, partonicDISValue th D ct (.antiquark f) Γ.rev i Q μ ε =
      partonicDISValue th D ct (.quark f) Γ i Q μ ε := by
    intro Γ hΓ
    have hg : Γ.g.gPower = 2 := ((Set.Finite.mem_toFinset _).mp hΓ).2
    have hg' : Γ.rev.g.gPower = 2 := hg
    have hn : ¬ Γ.g.gPower = 0 := by omega
    have hn' : ¬ Γ.rev.g.gPower = 0 := hn
    unfold partonicDISValue
    rw [ite_eq_right hn, ite_eq_right hn', ite_eq_left hg, ite_eq_left hg', h Γ hΓ]
  have h0 : ∀ Γ ∈ disGraphs th.nf 0, treeResidue ct (.antiquark f) ε (partonicDISValue th D ct (.antiquark f) Γ.rev i Q μ ε) =
      treeResidue ct (.quark f) ε (partonicDISValue th D ct (.quark f) Γ i Q μ ε) := by
    intro Γ hΓ
    have hg : Γ.g.gPower = 0 := ((Set.Finite.mem_toFinset _).mp hΓ).2
    have hg' : Γ.rev.g.gPower = 0 := hg
    rw [← disTree_eq th D ct (.antiquark f) Γ.rev i Q μ ε hg', ← disTree_eq th D ct (.quark f) Γ i Q μ ε hg, disTree_rev]
    rfl
  unfold partonicDISOrderTwo sumWithResidue
  dsimp only
  congr 1
  · exact congrArg₂ (· + ·) (sum_eq_of_rev h2 CoeffFn.delta)
      (sum_eq_of_rev (A := fun Γ => treeResidue ct (.antiquark f) ε (partonicDISValue th D ct (.antiquark f) Γ i Q μ ε)) h0
        CoeffFn.delta)
  · exact funext fun z => sum_eq_of_rev h2 fun C => C.plus z
  · exact funext fun z => sum_eq_of_rev h2 fun C => C.reg z

end HardKernelAnti

end DISFact
