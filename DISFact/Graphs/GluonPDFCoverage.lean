import DISFact.Graphs.GluonPDFProfile

namespace DISFact.GluonPDF

open _root_.DISFact.GE PartonicEval

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[G.38]** The two partonic gluon legs supply both target searches.
A unit entry on the incoming row suffices for the last search, even if
more than one coordinate is eligible. -/
theorem pin_of_unit (legs : partonicTreeLegs Γ .gluon) (R : MomentumRouting Γ) (q : LC)
    (unit : ∀ l, Γ.g.kind (Γ.g.vtx l) = .target →
      Γ.side (Γ.g.vtx (Γ.g.pair l)) = true →
      ∃ i, R.loopCoeff l i = 1 ∨ R.loopCoeff l i = -1) :
    ∃ l k L, externalPoint R q = some (l, k, L) := by
  obtain ⟨l, k, _, _, hl, hk, targets⟩ := gluon_legs legs
  let hs := (List.finRange Γ.g.nH).filter fun h => Γ.g.kind (Γ.g.vtx h) == .target
  have mem (h) : h ∈ hs ↔ h = l ∨ h = k := by simp [hs, targets]
  have left : hs.find? (fun h => Γ.side (Γ.g.vtx (Γ.g.pair h))) = some l := by
    refine find?_eq_some_of_unique ((mem l).mpr (.inl rfl)) hl ?_
    intro h mh test
    rcases (mem h).mp mh with e | e
    · exact e
    · subst h; simp [hk] at test
  have right : hs.find? (fun h => !Γ.side (Γ.g.vtx (Γ.g.pair h))) = some k := by
    refine find?_eq_some_of_unique ((mem k).mpr (.inr rfl)) (by simp [hk]) ?_
    intro h mh test
    rcases (mem h).mp mh with e | e
    · subst h; simp [hl] at test
    · exact e
  obtain ⟨i, hi⟩ := unit l ((targets l).mpr (.inl rfl)) hl
  cases pivot : (List.finRange Γ.g.loops).find? (fun j =>
      R.loopCoeff l j == 1 || R.loopCoeff l j == -1) with
  | none =>
    exact (List.find?_eq_none.mp pivot i (List.mem_finRange _) (by simpa using hi)).elim
  | some j =>
    refine ⟨l, k, pinExternal R q (momentum 1) l j (fun _ => ⟨0,0,0⟩), ?_⟩
    simp only [externalPoint, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
      Prod.mk.injEq]
    exact ⟨l, left, k, right, j, pivot, rfl, rfl, rfl⟩

/-- **[G.38]** A successful external pin certifies a unit coefficient
on the unique incoming target leg. -/
theorem unit_of_pin (legs : partonicTreeLegs Γ .gluon) (R : MomentumRouting Γ) (q : LC)
    (l k : Fin Γ.g.nH) (L : FullLoop Γ) (pin : externalPoint R q = some (l, k, L))
    (a : Fin Γ.g.nH) (ta : Γ.g.kind (Γ.g.vtx a) = .target)
    (sa : Γ.side (Γ.g.vtx (Γ.g.pair a)) = true) :
    ∃ i, R.loopCoeff a i = 1 ∨ R.loopCoeff a i = -1 := by
  simp only [externalPoint, Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq,
    Prod.mk.injEq] at pin
  obtain ⟨b, hb, _, _, i, hi, _⟩ := pin
  have tb : Γ.g.kind (Γ.g.vtx b) = .target := by simpa using List.mem_of_find?_eq_some hb
  have sb := List.find?_some hb
  obtain ⟨x, y, _, _, _, sy, targets⟩ := gluon_legs legs
  have unique (h) (th : Γ.g.kind (Γ.g.vtx h) = .target)
      (sh : Γ.side (Γ.g.vtx (Γ.g.pair h)) = true) : h = x := by
    rcases (targets h).mp th with eq | eq
    · exact eq
    · subst h; simp [sy] at sh
  rw [(unique a ta sa).trans (unique b tb sb).symm]
  exact ⟨i, by simpa using List.find?_some hi⟩

/-- **[G.38]** Reversing a half-edge reverses its measurement slope. -/
theorem cutSlope_pair (R : MomentumRouting Γ) (c : Fin Γ.g.loops → ℤ) (h : Fin Γ.g.nH) :
    cutSlope R c (Γ.g.pair h) = -cutSlope R c h := by
  simp [cutSlope, R.pair_loop, Finset.sum_neg_distrib]

namespace RealThreePorts

variable (r : RealThreePorts Γ)

/-- **[G.38]** On a target-preserving shift, conservation at the contact
makes the physical and Wilson slopes opposite on either side of the cut. -/
theorem opposite_slopes (R : MomentumRouting Γ) (c : Fin Γ.g.loops → ℤ)
    (hc : c ∈ hardDirs R) :
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    let h := if Γ.side r.v then r.s.c else Γ.g.pair r.s.c
    cutSlope R c h = -cutSlope R c w := by
  have ann : annihTarget R c = true := (List.mem_filter.mp hc).2
  have test := List.all_eq_true.mp ann (Γ.g.pair r.s.b) (List.mem_finRange _)
  have fixed : cutSlope R c (Γ.g.pair r.s.b) = 0 := by
    simpa [cutSlope, r.target] using test
  rw [cutSlope_pair, neg_eq_zero] at fixed
  have cons := R.cons_loop r.v
  change ((Γ.g.halfEdgesAt r.v).val.map R.loopCoeff).sum = 0 at cons
  rw [r.s.cover] at cons
  have rows : R.loopCoeff r.s.b + (R.loopCoeff r.s.c + R.loopCoeff r.s.a) = 0 := by
    simpa using cons
  have total : cutSlope R c r.s.b + (cutSlope R c r.s.c + cutSlope R c r.s.a) = 0 := by
    unfold cutSlope
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j _
    rw [← add_mul, ← add_mul]
    have hj := congrFun rows j
    simp only [Pi.add_apply, Pi.zero_apply] at hj
    rw [hj, zero_mul]
  rw [fixed, zero_add] at total
  have eq : cutSlope R c r.s.c = -cutSlope R c r.s.a := by omega
  cases side : Γ.side r.v <;> simp [cutSlope_pair, eq]

/-- **[G.38]** Characterize a successful zero directly from routing data.
Only the incoming row, uniqueness of the direction and the Wilson slope
remain to check. The physical cut slope follows from conservation. -/
theorem profile_of_rows (ok : Γ.IsGluonPDF) (legs : partonicTreeLegs Γ .gluon)
    (order : Γ.g.gluonPower = 2) (count : Γ.g.gluonContacts.card = 1)
    (kin : Kin nf) (hx : kin.x = 0) (gauge : kin.gaugeParam = 1)
    (g : ℝ) (j e : LC) (hj : j.plus = 0) (he : e.plus = 0) (z : ℝ) (ε : ℂ) :
    let w := if Γ.side r.v then r.s.a else Γ.g.pair r.s.a
    realBaseIntegral kin (r.numerator g j e) z ε = some 0 ↔
      ∃ R c, routing Γ = some R ∧ hardDirs R = [c] ∧ cutSlope R c w ≠ 0 ∧
        ∀ l, Γ.g.kind (Γ.g.vtx l) = .target →
          Γ.side (Γ.g.vtx (Γ.g.pair l)) = true →
          ∃ i, R.loopCoeff l i = 1 ∨ R.loopCoeff l i = -1 := by
  intro w
  have profile := r.profile_iff ok legs order count kin hx gauge g j e hj he z ε 0
  constructor
  · intro zero
    obtain ⟨R, l, k, L, c, hr, pin, dir, _⟩ := profile.mp zero
    obtain ⟨dirs, slope, _⟩ := (realDirection_iff _ _ _ _).mp dir
    exact ⟨R, c, hr, dirs, slope, unit_of_pin legs R kin.q l k L pin⟩
  · rintro ⟨R, c, hr, dirs, slope, unit⟩
    obtain ⟨l, k, L, pin⟩ := pin_of_unit legs R kin.q unit
    refine profile.mpr ⟨R, l, k, L, c, hr, pin, (realDirection_iff _ _ _ _).mpr
      ⟨dirs, slope, ?_⟩, rfl⟩
    have balance := r.opposite_slopes R c (by simp [dirs])
    dsimp only at balance
    rw [balance, neg_ne_zero]
    exact slope

end RealThreePorts
end DISFact.GluonPDF
