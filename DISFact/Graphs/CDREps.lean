import DISFact.Graphs.Uncross

/-!
# Chapter 3 — CDR over the extra dimensions only (Agent N, Q-G9 (b))

Decision Q-G9 (b) (project lead, 2026-12-04, PR #24): when the blob legs carry `k_T ≠ 0`, the hard
loop's transverse integral is `D.integral (2 − 2ε) 2`. The physical `l_T ∈ ℝ²` stays explicit (G
puts it in `vec` atoms), and only the `−2ε`-dimensional part `l_ε` is averaged. The `lT` atom stands
for `l̸_ε`. The averaging over the extra dimensions is

  `l̸_ε M l̸_ε ↦ (l_ε²/(d − 4)) (γ^a M γ_a − n̸ M n̸̄ − n̸̄ M n̸ + ê̸₁ M ê̸₁ + ê̸₂ M ê̸₂)`

([N.E1]): the full contraction minus the four physical directions (`g = n n̄ + n̄ n − ê₁ê₁ − ê₂ê₂ +
g_ε`). Here `l_ε² = l_ε·l_ε = −ρ²` is the Minkowski square, so that `M = 1` gives back `l̸_ε l̸_ε =
l_ε²`. Odd powers of `l̸_ε` vanish. The Dirac matrices stay `d`-dimensional, so this is still CDR.

* [N.E3]: in `DiracModelD.rules d` the bracket is exactly `(d − 4) γ₅ M γ₅`, because the four
  physical directions are the whole four-dimensional part of the model's contraction. So the extra
  pair is `l_ε² γ₅ M γ₅`: no `1/(d − 4)` survives in the Dirac algebra, and at `d = 4` the extra part
  vanishes ([N.E4]).
* [N.E5]: at `k_T = 0`, averaging the physical `l_T` as well gives back the `r = 0` CDR
  `(l_T²/(d − 2)) sandwichT` ([N.D7], [N.U11]), given the isotropic radial moments
  `⟨v²⟩ = (2/(d − 2)) ⟨l_T²⟩`, `⟨l_ε²⟩ = ((d − 4)/(d − 2)) ⟨l_T²⟩`. So G.34 and G.37/G.38 are in the
  same scheme (Q-G6 (a)).
-/

namespace DISFact

namespace Chain

section Pipeline

variable {V : Type*}

/-- **[N.E1] CDR over the extra dimensions of a flat term**, as `(degree 0, coefficient of l_ε²)`.
No `l̸_ε`: unchanged; an odd number: `0`; two: `l̸_ε M l̸_ε ↦ (l_ε²/(d − 4)) (γ^a M γ_a − n̸ M n̸̄ −
n̸̄ M n̸ + ê̸₁ M ê̸₁ + ê̸₂ M ê̸₂)` with a fresh label `a`; four or more: `none`. -/
noncomputable def cdrTermEps (n nb e₁ e₂ : V) (d : ℂ) (t : FTerm V) :
    Option (List (FTerm V) × List (FTerm V)) :=
  if ltCount t.2 = 0 then some ([t], [])
  else if ltCount t.2 % 2 = 1 then some ([], [])
  else if ltCount t.2 = 2 then
    match splitLT2 t.2 with
    | some (L, M, R) =>
      some ([], [(t.1 / (d - 4),
          L ++ Atom.idx (freshLabel t.2) :: (M ++ Atom.idx (freshLabel t.2) :: R)),
        (-(t.1 / (d - 4)), L ++ Atom.vec n :: (M ++ Atom.vec nb :: R)),
        (-(t.1 / (d - 4)), L ++ Atom.vec nb :: (M ++ Atom.vec n :: R)),
        (t.1 / (d - 4), L ++ Atom.vec e₁ :: (M ++ Atom.vec e₁ :: R)),
        (t.1 / (d - 4), L ++ Atom.vec e₂ :: (M ++ Atom.vec e₂ :: R))])
    | none => none
  else none

/-- **[N.E2] The pipeline with extra-dimension CDR:** `cdrTermEps` on every term, then
elimination of every Lorentz pair ([N.U8]). Returns `(w₀, w₁)` with value `w₀ + l_ε² w₁`, or
`none` (four or more `l̸_ε` in a term, or a label not occurring exactly twice). -/
noncomputable def uncrossSplitEps (n nb e₁ e₂ : V) (d : ℂ) (ts : List (FTerm V)) :
    Option (List (FTerm V) × List (FTerm V)) :=
  match ts.mapM (cdrTermEps n nb e₁ e₂ d) with
  | none => none
  | some parts =>
    let ts0 := (parts.map Prod.fst).flatten.flatMap fun t => elimN d t.2.length t
    let ts1 := (parts.map Prod.snd).flatten.flatMap fun t => elimN d t.2.length t
    if (ts0 ++ ts1).all (fun t => labelFree t.2) then some (ts0, ts1) else none

end Pipeline

section Model

open DiracModel4

/-- **[N.E3.aux]** The model's sandwich is the four-dimensional index sum plus `(d − 4) γ₅ X γ₅`. -/
theorem swLin_rules (d : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    swLin (DiracModelD.rules d) X = S4 X + (d - 4) • (γ5 * X * γ5) := by
  rw [show swLin (DiracModelD.rules d) X =
      DiracModelD.contract d (DiracTraceRules.sandwich DiracModel4.γ X) from rfl,
    DiracModelD.contract_sandwich, DiracModel4.contract_sandwich]
  rfl

/-- **[N.E3] The extra-dimensional sandwich in the model:**
`γ^μ X γ_μ − n̸ X n̸̄ − n̸̄ X n̸ + ê̸₁ X ê̸₁ + ê̸₂ X ê̸₂ = (d − 4) γ₅ X γ₅` in `DiracModelD.rules d`, for
every matrix `X` (`n = e₀ + e₃`, `n̄ = (e₀ − e₃)/2`). -/
theorem extra_sandwich (d : ℂ) (X : Matrix (Fin 4) (Fin 4) ℂ) :
    swLin (DiracModelD.rules d) X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP +
        DiracModel4.γ FourD.e1 * X * DiracModel4.γ FourD.e1 +
        DiracModel4.γ FourD.e2 * X * DiracModel4.γ FourD.e2 =
      (d - 4) • (γ5 * X * γ5) := by
  have h := S4_transverse X
  rw [swLin_rules]
  rw [sub_eq_iff_eq_add] at h
  rw [show S4 X + (d - 4) • (γ5 * X * γ5) - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
      DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP =
      (S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) + (d - 4) • (γ5 * X * γ5) by abel]
  rw [sub_eq_iff_eq_add.mpr h]
  abel

/-- **[N.E4] At `d = 4` the extra part vanishes.** -/
theorem extra_sandwich_four (X : Matrix (Fin 4) (Fin 4) ℂ) :
    swLin (DiracModelD.rules 4) X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP +
        DiracModel4.γ FourD.e1 * X * DiracModel4.γ FourD.e1 +
        DiracModel4.γ FourD.e2 * X * DiracModel4.γ FourD.e2 = 0 := by
  rw [extra_sandwich]; simp

/-- **[N.E3] The five terms of `cdrTermEps` in `DiracModelD.rules d`:** eliminating the fresh pair
([N.U3], exact for an interior without labels, [N.U5]) and adding the four physical-direction terms
gives `c (d − 4) · L γ₅ M γ₅ R`. With `c = t₁/(d − 4)` ([N.E1]) this is `t₁ · L γ₅ M γ₅ R` for
`d ≠ 4`: the extra-dimensional `l̸_ε` anticommutes with the four-dimensional `γ`'s, and
`l̸_ε M l̸_ε = l_ε² γ₅ M γ₅`. -/
theorem eps_pair_rules (d : ℂ) (x : ℕ → Fin 4 → ℂ) (l : Fin 4 → ℂ) (c : ℂ)
    (L M R : List (Atom (Fin 4 → ℂ))) :
    fsum (DiracModelD.rules d) x l ((cpair d M).map fun t' => (c * t'.1, L ++ t'.2 ++ R)) -
        c • (wordEnv (DiracModelD.rules d) x l L *
          (DiracModel4.γ FourD.nP * wordEnv (DiracModelD.rules d) x l M *
            DiracModel4.γ FourD.nM) * wordEnv (DiracModelD.rules d) x l R) -
        c • (wordEnv (DiracModelD.rules d) x l L *
          (DiracModel4.γ FourD.nM * wordEnv (DiracModelD.rules d) x l M *
            DiracModel4.γ FourD.nP) * wordEnv (DiracModelD.rules d) x l R) +
        c • (wordEnv (DiracModelD.rules d) x l L *
          (DiracModel4.γ FourD.e1 * wordEnv (DiracModelD.rules d) x l M *
            DiracModel4.γ FourD.e1) * wordEnv (DiracModelD.rules d) x l R) +
        c • (wordEnv (DiracModelD.rules d) x l L *
          (DiracModel4.γ FourD.e2 * wordEnv (DiracModelD.rules d) x l M *
            DiracModel4.γ FourD.e2) * wordEnv (DiracModelD.rules d) x l R) =
      (c * (d - 4)) • (wordEnv (DiracModelD.rules d) x l L *
        (γ5 * wordEnv (DiracModelD.rules d) x l M * γ5) * wordEnv (DiracModelD.rules d) x l R) := by
  set WL := wordEnv (DiracModelD.rules d) x l L
  set WM := wordEnv (DiracModelD.rules d) x l M
  set WR := wordEnv (DiracModelD.rules d) x l R
  rw [fsum_map_frame, fsum_cpair_rules]
  rw [show (c * (d - 4)) • (WL * (γ5 * WM * γ5) * WR) =
      c • (WL * ((d - 4) • (γ5 * WM * γ5)) * WR) by
    rw [mul_smul_comm, smul_mul_assoc, smul_smul]]
  rw [← extra_sandwich d]
  simp only [mul_sub, sub_mul, mul_add, add_mul, smul_sub, smul_add]
  rfl

/-- **[N.E5] Same scheme at `k_T = 0`** (Q-G6 (a)). With isotropic radial moments in `d − 2`
transverse dimensions, `⟨v²⟩ = (2/(d − 2)) T` for the physical two dimensions and
`⟨l_ε²⟩ = ((d − 4)/(d − 2)) T` for the extra ones (`T = ⟨l_T²⟩`), the `r = 2` reduction — the
two-dimensional average of the physical part, `(⟨v²⟩/2)(S₄X − n̸Xn̸̄ − n̸̄Xn̸)` ([N.U14]), plus the
extra-dimension CDR ([N.E1], [N.E3]) — equals the `r = 0` CDR `(T/(d − 2)) sandwichT(X)` ([N.D7],
[N.U11]) in `DiracModelD.rules d`, for `d ≠ 2, 4`. -/
theorem same_scheme (d : ℂ) (hd2 : d ≠ 2) (hd4 : d ≠ 4) (T : ℂ)
    (X : Matrix (Fin 4) (Fin 4) ℂ) :
    ((2 / (d - 2) * T) / 2) • (S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) +
      (((d - 4) / (d - 2) * T) / (d - 4)) •
        (swLin (DiracModelD.rules d) X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
          DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP +
          DiracModel4.γ FourD.e1 * X * DiracModel4.γ FourD.e1 +
          DiracModel4.γ FourD.e2 * X * DiracModel4.γ FourD.e2) =
      (T / (d - 2)) • (swLin (DiracModelD.rules d) X -
        DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) := by
  have h2 : d - 2 ≠ 0 := sub_ne_zero.2 hd2
  have h4 : d - 4 ≠ 0 := sub_ne_zero.2 hd4
  have hT := S4_transverse X
  rw [extra_sandwich, swLin_rules, hT]
  rw [show S4 X + (d - 4) • (γ5 * X * γ5) - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
      DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP =
      (S4 X - DiracModel4.γ FourD.nP * X * DiracModel4.γ FourD.nM -
        DiracModel4.γ FourD.nM * X * DiracModel4.γ FourD.nP) + (d - 4) • (γ5 * X * γ5) by abel,
    hT]
  rw [smul_smul, smul_add, smul_smul]
  congr 1
  · congr 1; field_simp
  · congr 1; field_simp

end Model

end Chain

end DISFact
