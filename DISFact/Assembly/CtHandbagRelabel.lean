import DISFact.Graphs.RelabelValue

/-!
# Relabelling invariance of the counterterm data ([R.15a.3.p2i], B63)

Generic first steps of [R.15a.3.p2i]: the counterterm order sum [GE.E14s] and the counterterm
coefficient [GE.E14r] do not depend on the labelling of the graph.
-/

namespace DISFact

namespace GE

variable {nf : ℕ} (Γ : CutGraph nf) (σV : Equiv.Perm (Fin Γ.g.nV)) (σH : Equiv.Perm (Fin Γ.g.nH))

/-- **[R.15a.3.p2i.h1]** The total counterterm order [GE.E14s] is relabelling invariant. -/
theorem ctOrderSum_relabel : ctOrderSum (Γ := Γ.relabel σV σH) = ctOrderSum (Γ := Γ) := by
  unfold ctOrderSum
  exact Equiv.sum_comp σV.symm (fun v => (Γ.g.kind v).ctOrder.getD 0)

/-- **[R.15a.3.p2i.h2]** The counterterm coefficient [GE.E14r] of a term of a relabelled graph is
that of any term of the original graph with the same kinematics. -/
theorem ctCoeff_relabel (t : Term (Γ.relabel σV σH)) (t' : Term Γ) (hk : t.kin = t'.kin)
    (ε : ℂ) : ctCoeff t ε = ctCoeff t' ε := by
  unfold ctCoeff
  rw [hk]
  exact Equiv.prod_comp σV.symm (fun v => match (Γ.g.kind v).ctOrder with
    | some _ => t'.kin.ct (Γ.g.kind v) ε
    | none => 1)


end GE

end DISFact
