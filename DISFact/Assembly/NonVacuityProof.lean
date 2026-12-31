import DISFact.Assembly.NonVacuityLowAssembly
import DISFact.Assembly.NonVacuityFamilies
import DISFact.Assembly.NonVacuityLadderBound
import DISFact.Assembly.NonVacuityVertexMirror
import DISFact.Assembly.NonVacuityVertexBoundRealAll
import DISFact.Assembly.NonVacuityVertexBoundVirtEnd

/-!
# The assumptions of the one-loop theorem can hold together: proof of [P5.V.1]

The target is `edgeQuarkTarget` (density `(1 - k⁺/P⁺)²` times a fixed function of `k⁻`, `k_T`), in Feynman gauge. The
low orders and the classification of the graphs are in `NonVacuityLowAssembly.lean`. At one loop four classes of forward
graphs are left. For each of them the sum over the cuts of the remainder has a limit at `ε = 0` for every `Q > 0`, and
the limit falls like a power of `1/Q`:

- struck line: `orderBound_struck`;
- ladder: `orderBound_ladder`;
- first vertex order: `exactVertexLimit_first`, from the bounds of the real, virtual and Born parts at `ε ≠ 0`;
- second vertex order: complex conjugate of the first, `orderBound_vertex_of_first`.
-/

namespace DISFact

open NonVac

/-- **[P5.V.1.h1]** The bound of the exact cuts of the first vertex order for the witness, in Feynman gauge. -/
theorem NonVac.exactVertexLimit_first_all (th : QCDTheory) (hξ : th.gaugeParam = 1) (f : Fin th.nf) :
    ExactVertexLimit th f (fun σV σH => (HardKernelReal.outerLeftG f).relabel σV σH)
      (fun σV σH => (HardKernelReal.vertexG f).relabel σV σH) :=
  exactVertexLimit_first th hξ f fun i _ hx hx1 =>
    ⟨epsSmall_vtxDR th.nf f (th.charge f) i hx hx1, epsSmall_vtxDV th f (th.charge f) i hx hx1,
      epsSmall_vtxDB th f (th.charge f) i hx hx1⟩

/-- **[P5.V.1] The assumptions of [P5.S.5] are jointly satisfiable, by a nontrivial target.** For every theory in Feynman
gauge there is one valid MS-bar scheme such that every flavor with nonzero charge has a target with H3, H1 finiteness
through `K = 2` and `GraphRemainderSuppressed`, a nonzero quark density and a nonzero structure function at order `g_s⁰`.
It says nothing about H4 and H5 ([P5.V]). -/
theorem oneLoop_graphRemainder_hypotheses_nonvacuous : OneLoopGraphRemainderNonvacuous :=
  NonVacuityZero.nonvacuous_of_families fun th hξ f _ =>
    have hv := orderBound_vertex_of_first f hξ (exactVertexLimit_first_all th hξ f)
    familyBound_of_orders hξ f hv.1 (orderBound_ladder hξ f) hv.2

end DISFact
