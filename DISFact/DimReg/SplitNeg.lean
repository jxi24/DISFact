import DISFact.DimReg.SplitDR

/-!
# [R.15a.3.E.h2m11] The split continuation is odd

`radialDimReg.integral s r (−f) = −radialDimReg.integral s r f` for every integrand `f`
(admissible or not), and the UV subtraction [G.35s.d8] is odd in its input when the large-`t`
limits defining it exist. Used by the Furry pairing of the N2 cat's-ears labellings ([h2m], B67).
-/

namespace DISFact.DR

open Complex MeasureTheory Set Filter Topology

/-- **[R.15a.3.E.h2m11a]** Radial admissibility passes to the negated profile. -/
theorem nonempty_radialAdmissible_neg {f : ℝ → ℂ} (hf : Nonempty (RadialAdmissible f)) :
    Nonempty (RadialAdmissible fun ρ => -f ρ) :=
  ⟨(nonempty_radialAdmissible_zero.some.addSmul hf.some (-1)).congr fun ρ _ => by ring⟩

/-- **[R.15a.3.E.h2m11b]** The radial continuation is odd (every profile, every `s`). -/
theorem radialDRAny_neg (f : ℝ → ℂ) (s : ℂ) :
    radialDRAny (fun ρ => -f ρ) s = -radialDRAny f s := by
  by_cases hf : Nonempty (RadialAdmissible f)
  · have h := radialDRAny_add_smul hf nonempty_radialAdmissible_zero (-1) s
    have e : (fun ρ => -1 * f ρ + 0) = fun ρ => -f ρ := funext fun ρ => by ring
    rw [e, radialDRAny_zero] at h
    linear_combination h
  · have hf' : ¬ Nonempty (RadialAdmissible fun ρ => -f ρ) := fun h' => hf (by
      have e : (fun ρ => -(fun ρ => -f ρ) ρ) = f := funext fun ρ => neg_neg _
      exact e ▸ nonempty_radialAdmissible_neg h')
    unfold radialDRAny
    rw [dif_neg hf, dif_neg hf', neg_zero]

/-- **[R.15a.3.E.h2m11c]** The transverse continuation is odd. -/
theorem transverseDR_neg (s : ℂ) (r : ℕ) (f : DRIntegrand r) (v : EuclideanSpace ℝ (Fin r)) :
    transverseDR s r (-f) v = -transverseDR s r f v := by
  have e : (-f) v = fun ρ => -f v ρ := rfl
  simp only [transverseDR, e, radialDRAny_neg]
  ring

/-- **[R.15a.3.E.h2m11d]** Continuations of pieces of `−f` are the negated continuations. -/
theorem ContinuesPiece.neg {r : ℕ} {f : DRIntegrand r} {A : Set (EuclideanSpace ℝ (Fin r))}
    {H : Set ℂ} {G : ℂ → ℂ} (h : ContinuesPiece r f A H G) : ContinuesPiece r (-f) A H (-G) := by
  refine ⟨fun z hz => (h.1 z hz).neg, ?_⟩
  filter_upwards [h.2] with s hs
  obtain ⟨i, e⟩ := hs
  have ht : transverseDR s r (-f) = fun v => -transverseDR s r f v :=
    funext fun v => transverseDR_neg s r f v
  refine ⟨?_, ?_⟩
  · rw [ht]; exact i.neg
  · rw [pieceIntegral, ht, integral_neg, Pi.neg_apply, e]
    rfl

/-- **[R.15a.3.E.h2m11e]** IR continuation of `−f`. -/
theorem IRContinues.neg {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G : ℂ → ℂ}
    (h : IRContinues r f R G) : IRContinues r (-f) R (-G) :=
  let ⟨σ, hσ⟩ := h; ⟨σ, hσ.neg⟩

/-- **[R.15a.3.E.h2m11f]** UV continuation of `−f`. -/
theorem UVContinues.neg {r : ℕ} {f : DRIntegrand r} {R : ℝ} {G : ℂ → ℂ}
    (h : UVContinues r f R G) : UVContinues r (-f) R (-G) :=
  let ⟨σ, hσ⟩ := h; ⟨σ, hσ.neg⟩

/-- **[R.15a.3.E.h2m11g]** The split value of `−f` is minus that of `f` where both pieces of `f`
continue. -/
theorem splitValue_neg {r : ℕ} {f : DRIntegrand r} {R : ℝ} (h₁ : ∃ G, IRContinues r f R G)
    (h₂ : ∃ G, UVContinues r f R G) : splitValue r (-f) R = -splitValue r f R := by
  obtain ⟨G₁, h₁⟩ := h₁
  obtain ⟨G₂, h₂⟩ := h₂
  have hNF : MeromorphicNFOn (-splitValue r f R) univ := fun z hz => by
    have h := (meromorphicNFOn_splitValue r f R hz).smul_const (s := (-1 : ℂ))
    rwa [neg_one_smul] at h
  refine eq_of_meromorphicNFOn_of_codiscrete (meromorphicNFOn_splitValue _ _ _) hNF
    ((splitValue_eventuallyEq h₁.neg h₂.neg).trans ?_)
  filter_upwards [splitValue_eventuallyEq h₁ h₂] with s hs
  simp only [Pi.add_apply, Pi.neg_apply] at hs ⊢
  rw [hs]
  ring

/-- **[R.15a.3.E.h2m11h]** A stable radius of `f` is a stable radius of `−f`. -/
theorem StableRadius.neg {r : ℕ} {f : DRIntegrand r} {R₀ : ℝ} (h : StableRadius r f R₀) :
    StableRadius r (-f) R₀ := by
  refine ⟨h.1, fun R hR => ?_⟩
  obtain ⟨⟨G₁, a⟩, ⟨G₂, b⟩, e⟩ := h.2 R hR
  obtain ⟨a₀, b₀, -⟩ := h.2 R₀ le_rfl
  exact ⟨⟨-G₁, a.neg⟩, ⟨-G₂, b.neg⟩, by
    rw [splitValue_neg ⟨_, a⟩ ⟨_, b⟩, splitValue_neg a₀ b₀, e]⟩

/-- **[R.15a.3.E.h2m11] The split continuation is odd** (every integrand). -/
theorem splitDR_neg (r : ℕ) (f : DRIntegrand r) : splitDR r (-f) = -splitDR r f := by
  by_cases h : ∃ R₀, StableRadius r f R₀
  · obtain ⟨R₀, h⟩ := h
    obtain ⟨a₀, b₀, -⟩ := h.2 R₀ le_rfl
    rw [splitDR_eq h.neg, splitDR_eq h, splitValue_neg a₀ b₀]
  · have h' : ¬ ∃ R₀, StableRadius r (-f) R₀ := fun ⟨R₀, h'⟩ => h ⟨R₀, by
      simpa only [neg_neg] using h'.neg⟩
    unfold splitDR
    rw [dif_neg h, dif_neg h', neg_zero]

/-- **[R.15a.3.E.h2m11i]** `radialDimReg` is odd in the integrand. -/
theorem radialDimReg_integral_neg (s : ℂ) (r : ℕ) (f : DRIntegrand r) :
    radialDimReg.integral s r (-f) = -radialDimReg.integral s r f := by
  show splitDR r (-f) s = -splitDR r f s
  rw [splitDR_neg]
  rfl

end DISFact.DR
