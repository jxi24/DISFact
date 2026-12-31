import DISFact.Graphs.GraphExpr

/-! # [G.38] Same-side quark pairs after the B184 ordering change -/
namespace DISFact.GE

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.E11]** A same-side quark–antiquark pair is read quark first
in either enumeration, without any relation between unlike amplitudes. -/
theorem targetFactorEdges_quark_pair (t : Term Γ) (w : Fin Γ.g.nV)
    {a b : Fin Γ.g.nH} (hp : (hList Γ w).Perm [a,b])
    (side : Γ.side (Γ.g.vtx (Γ.g.pair a)) = Γ.side (Γ.g.vtx (Γ.g.pair b)))
    {f g : Fin nf} (ha : Γ.g.field a = .quark f) (hb : Γ.g.field b = .antiquark g) :
    targetFactorEdges t w = [a,b] := by
  have lt : targetLegOrderKey (Γ := Γ) a < targetLegOrderKey b := by
    unfold targetLegOrderKey
    rw [side,ha,hb]
    exact Nat.add_lt_add_left (lt_of_lt_of_le f.isLt (Nat.le_add_right nf g.val)) _
  rw [targetFactorEdges_sort]
  rcases List.perm_pair.mp hp with h|h <;> rw [h] <;> simp [lt.le,not_le.mpr lt]

end DISFact.GE
