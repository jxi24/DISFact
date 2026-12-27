import DISFact.Assembly.HardKernelRegionRealRungTrace
import DISFact.Assembly.HardKernelRegionLimReal
import DISFact.Assembly.HardKernelVertexRegionSum
import DISFact.Assembly.HardKernelTwoCut
import DISFact.Assembly.OrderTwoLadderFlip

/-!
# [P4.h13.reg.c6] The value of the region term `T_{T} Γ` of the rung

The pre-integrand is the hard factor `rungH` times the target density at `(k̂⁺, k⁻, k_T)` (`RealForm`); its limit value
is the numerator of the one-loop kernel `disOneLoop … (ladderG f)` over `P⁺`. So the value of the region term is `x`
times the convolution of this kernel with the bare tree PDF, for every labelling, and for the class sum.
-/

namespace DISFact.RegionReal

open Complex Filter Set Topology MeasureTheory Chain _root_.DISFact.GE _root_.DISFact.PartonicEval
  _root_.DISFact.CtGraphs _root_.DISFact.OrderTwo _root_.DISFact.HardKernelReal _root_.DISFact.RegionLim

variable {nf : ℕ} {f : Fin nf}

/-! ### Kinematics -/

/-- **[P4.h13.reg.c6.h1]** The scalar products on the two cut lines, `lm` the gluon's minus component and `kh = k̂⁺`:
the denominator, and the metric and momenta traces. -/
theorem rung_kin {lp lm kh xP qm ρ s : ℝ} {v : EuclideanSpace ℝ (Fin 2)} (hs : s * s = 1)
    (h1 : 2 * lp * lm = ‖v‖ ^ 2 + ρ ^ 2) (h2 : 2 * (kh - lp - xP) * (qm - lm) = ‖v‖ ^ 2 + ρ ^ 2) :
    let r : LC := ⟨kh - lp, -lm, (-s) • v⟩
    let k : LC := ⟨kh - lp - xP, qm - lm, (-s) • v⟩
    LC.dot r r - ρ ^ 2 = -(2 * kh * lm) ∧
      2 * (LC.dot r k - ρ ^ 2) * LC.dot r ⟨1, 0, 0⟩ - (LC.dot r r - ρ ^ 2) * LC.dot k ⟨1, 0, 0⟩ =
        2 * (lm * (kh - xP) * qm) := by
  intro r k
  have hv : inner ℝ ((-s) • v) ((-s) • v) = ‖v‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    linear_combination ‖v‖ ^ 2 * hs
  simp only [r, k, LC.dot, hv, inner_zero_right]
  constructor
  · linear_combination h1
  · linear_combination (-lm) * h2 + (-qm) * h1

/-- **[P4.h13.reg.c6.h2]** The vector `(P, 0, 0)`. -/
theorem cvec_plus (P : ℝ) : cvec ⟨P, 0, 0⟩ = (P : ℂ) • cvec ⟨1, 0, 0⟩ := by
  ext i
  fin_cases i <;> simp [cvec, LC.toMink] <;> ring

/-! ### The form of the pre-integrand -/

/-- **[P4.h13.reg.c6.d1]** The metric coefficient of the hard factor of the rung. -/
noncomputable def rungC1 (K : Kin nf) (f : Fin nf) (P x qm : ℝ) (ε : ℂ) : ℂ :=
  realPre (K.charge f) * (32 * (1 - ε) ^ 2 * (photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ K.Q K.i).1)

/-- **[P4.h13.reg.c6.d2]** The momenta coefficient of the hard factor of the rung. -/
noncomputable def rungC2 (K : Kin nf) (f : Fin nf) (P x qm : ℝ) (ε : ℂ) : ℂ :=
  realPre (K.charge f) * (32 * (1 - ε) * (photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ K.Q K.i).2)

/-- **[P4.h13.reg.c6.a] The region term `T_{T} Γ` of the rung is of real-emission form** [P4.h13.reg.b.d13]. -/
theorem realForm_ladder {R : MomentumRouting (ladderG f)} {k j : Fin (ladderG f).g.loops}
    (h : LoopRoute R (2 : Fin 12) k j) (K : Kin nf) (hpdf : K.pdf = none) (l : List (UVSub (ladderG f)))
    {P x qm : ℝ} (hq : (factorKin K).q = ⟨-(x * P), qm, 0⟩) (hP : (factorKin K).projectorP = ⟨P, 0, 0⟩) :
    RealForm (realT0 K R l) k j (2 : Fin 12) (8 : Fin 12) (R.loopCoeff (0 : Fin 12) k) (R.loopCoeff (8 : Fin 12) j)
      P x qm (fun ε => rungH (rungC1 K f P x qm ε) (rungC2 K f P x qm ε) P x qm) (K.T.treeQuarkDensity f) where
  two := twoCutReal_ladder h K l
  loops := by simp [FGraph.loops]
  pdf := hpdf
  pct := rfl
  ons := (insertions_ladder f R _ rfl).2
  shape := h.shape
  q := hq
  pre := by
    intro ℓ ρ η ε hε hη c1 c2
    set a := R.loopCoeff (0 : Fin 12) k with ha
    set s := R.loopCoeff (8 : Fin 12) j with hs
    set tt := ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 with htt
    set lp : ℝ := s * (ℓ j).1 with hlp
    set H : HardSplit (ladderG f) := ⟨Pi.single j 1, twoCutRealMom k j a s (-(x * P)) qm ρ ℓ, -ρ ^ 2, true⟩ with hH
    have ha0 : (a : ℝ) ≠ 0 := by rcases h.pk with e | e <;> rw [ha, e] <;> norm_num
    have hss : (s : ℝ) * s = 1 := by rcases h.gj with e | e <;> rw [hs, e] <;> norm_num
    have r2 := fun i => (route_ladder R).eq (8 : Fin 12) i
    have r6 := fun i => (route_ladder R).eq (6 : Fin 12) i
    have r4 := fun i => (route_ladder R).eq (4 : Fin 12) i
    simp only [show (![(1, 0), (-1, 0), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) 8 = (1, -1) from rfl] at r2
    simp only [show (![(1, 0), (-1, 0), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) 6 = (0, 1) from rfl] at r6
    simp only [show (![(1, 0), (-1, 0), (0, 1), (0, -1), (0, 1), (0, -1), (0, 1), (-1, 0), (1, -1), (1, 0),
      (0, -1), (-1, 1)] : Fin 12 → ℤ × ℤ) 4 = (0, 1) from rfl] at r4
    have g2k : R.loopCoeff (2 : Fin 12) k = a := by have := r2 k; have := h.gk; omega
    have g2j : R.loopCoeff (2 : Fin 12) j = -s := by have := r2 j; have := h.pj; omega
    have g6k : R.loopCoeff (6 : Fin 12) k = a := by have := r6 k; omega
    have g6j : R.loopCoeff (6 : Fin 12) j = -s := by have := r6 j; omega
    have g4k : R.loopCoeff (4 : Fin 12) k = a := by have := r4 k; omega
    have g4j : R.loopCoeff (4 : Fin 12) j = -s := by have := r4 j; omega
    obtain ⟨q2, q6, q4⟩ : R.qCoeff (2 : Fin 12) = 1 ∧ R.qCoeff (6 : Fin 12) = 0 ∧ R.qCoeff (4 : Fin 12) = 0 := by
      obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
      have q0 := h.q0
      have q8 := h.q8
      have p0 := pr 0
      have p1 := pr 1
      have p2 := pr 2
      have p3 := pr 3
      have p4 := pr 4
      have p8 := pr 8
      simp at p0 p1 p2 p3 p4 p8 v0 v1 v2 v3 v4 q0 q8 ⊢
      omega
    set lm := gluonMinus lp tt with hlm
    set kh := realPlus (-(x * P)) qm lp tt with hkh
    have Lk : H.loops k = ⟨kh / a, (ℓ k).1, (ℓ k).2⟩ := ite_eq_left rfl
    have Lj : H.loops j = ⟨(ℓ j).1, s * lm, (ℓ j).2⟩ := ite_eq_right h.ne.symm
    have hm := fun (e : Fin 12) he => h.mom (by decide) (factorKin K) l (e := e) he H.loops
    have hc := fun (e : Fin 12) he => h.lt (by decide) (factorKin K) l (e := e) he
    let r : LC := ⟨kh - lp, -lm, (-(s : ℝ)) • (ℓ j).2⟩
    let k' : LC := ⟨kh - lp - x * P, qm - lm, (-(s : ℝ)) • (ℓ j).2⟩
    have m6 : (realT0 K R l).factorTerm.propMom (6 : Fin 12) H.loops = r := by
      refine (hm 6 (by decide)).trans ?_
      rw [Lk, Lj, g6k, g6j, q6]
      simp only [r, LC.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [hlp]; field_simp; ring
      · push_cast; linear_combination (-lm) * hss
      · push_cast; rfl
    have m4 : (realT0 K R l).factorTerm.propMom (4 : Fin 12) H.loops = r := by
      refine (hm 4 (by decide)).trans ?_
      rw [Lk, Lj, g4k, g4j, q4]
      simp only [r, LC.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [hlp]; field_simp; ring
      · push_cast; linear_combination (-lm) * hss
      · push_cast; rfl
    have m2 : (realT0 K R l).factorTerm.propMom (2 : Fin 12) H.loops = k' := by
      refine (hm 2 (by decide)).trans ?_
      rw [Lk, Lj, g2k, g2j, q2, hq]
      simp only [k', LC.mk.injEq]
      refine ⟨?_, ?_, ?_⟩
      · push_cast; rw [hlp]; field_simp; ring
      · push_cast; linear_combination (-lm) * hss
      · push_cast; rfl
    have t6 : ltCoeff (realT0 K R l).factorTerm H.dir (6 : Fin 12) = ((-s : ℤ) : ℂ) :=
      (hc 6 (by decide)).trans (by rw [g6j])
    have t4 : ltCoeff (realT0 K R l).factorTerm H.dir (4 : Fin 12) = ((-s : ℤ) : ℂ) :=
      (hc 4 (by decide)).trans (by rw [g4j])
    have t2 : ltCoeff (realT0 K R l).factorTerm H.dir (2 : Fin 12) = ((-s : ℤ) : ℂ) :=
      (hc 2 (by decide)).trans (by rw [g2j])
    have hσ : ((-s : ℤ) : ℂ) * ((-s : ℤ) : ℂ) = 1 := by
      have : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = 1 := by exact_mod_cast hss
      push_cast at this ⊢
      linear_combination this
    have k1 : 2 * lp * lm = ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 := by
      rw [hlm, gluonMinus]; field_simp; rfl
    have k2 : 2 * (kh - lp - x * P) * (qm - lm) = ‖(ℓ j).2‖ ^ 2 + ρ ^ 2 := by
      have c2' : qm - lm ≠ 0 := c2.ne'
      rw [hkh, realPlus, ← hlm]; field_simp; rw [htt]; ring
    obtain ⟨d1, d2⟩ := rung_kin (s := s) hss k1 k2
    have hX : ∀ e : Fin 12, (realT0 K R l).factorTerm.propMom e H.loops = r →
        ltCoeff (realT0 K R l).factorTerm H.dir e = ((-s : ℤ) : ℂ) →
        sqD (realT0 K R l).factorTerm H e = ((-(2 * kh * lm) : ℝ) : ℂ) := by
      intro e e1 e2
      unfold sqD
      rw [e1, e2, sq, hσ, ← d1]
      simp only [hH]
      push_cast
      ring
    have hd : (4 - 2 * ε : ℂ) ≠ 4 := by
      intro hh; apply hε; linear_combination (-1 / 2 : ℂ) * hh
    obtain ⟨M1, M2⟩ := hardMat_rung (realT0 K R l).factorTerm (fun _ => rfl) (fun _ => rfl) H rfl η hd hσ m6 m2 m4
      t6 t2 t4 (hX 6 m6 t6) (hX 4 m4 t4) hP
    have hdens : (⟨a * (H.loops k).plus, a * (H.loops k).minus, (a : ℝ) • (H.loops k).perp⟩ : LC) =
        ⟨kh, a * (ℓ k).1, (a : ℝ) • (ℓ k).2⟩ := by
      rw [Lk, LC.mk.injEq]
      exact ⟨by field_simp, rfl, rfl⟩
    refine (preIntegrandD_ladder h K hpdf l H η (4 - 2 * ε)).trans ?_
    rw [← ha, hdens]
    have T1 := trace_rungWord (4 - 2 * ε) (H.lsq : ℂ) (cvec r) (cvec k') (cvec ⟨1, 0, 0⟩)
    have hn : DiracModel4.g (cvec ⟨1, 0, 0⟩) (cvec ⟨1, 0, 0⟩) = 0 := by rw [g_cvec]; simp [LC.dot]
    have T2 := trace_rungWordP (4 - 2 * ε) (P : ℂ) hn (cvec r) (cvec k')
    have T3 : ∀ z : ℂ, ((z • DiracModel4.γ (cvec ⟨P, 0, 0⟩)) * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace =
        0 := by
      intro z
      rw [smul_mul_assoc, mul_smul_comm, Matrix.trace_smul, Matrix.trace_smul, trace_two, g_cvec]
      simp [LC.dot]
    have N1 : (((nestMat (4 - 2 * ε) (cvec r) (cvec k') (cvec r) +
        ((H.lsq * (2 - (4 - 2 * ε)) ^ 2 : ℂ) • DiracModel4.γ (cvec r) +
          ((-(H.lsq * (2 - (4 - 2 * ε)) ^ 2) : ℂ) • DiracModel4.γ (cvec k') +
            (H.lsq * (2 - (4 - 2 * ε)) ^ 2 : ℂ) • DiracModel4.γ (cvec r)))) *
              ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace : ℂ) =
        16 * (1 - ε) ^ 2 * ((lm * (kh - x * P) * qm : ℝ) : ℂ) := by
      refine T1.trans ?_
      rw [g_cvec, g_cvec, g_cvec, g_cvec]
      have d2' := congrArg (fun y : ℝ => (y : ℂ)) d2
      simp only [hH]
      push_cast at d2' ⊢
      linear_combination 8 * (1 - ε) ^ 2 * d2'
    have N2 : (((rungMat (4 - 2 * ε) (cvec ⟨P, 0, 0⟩) (cvec r) (cvec k') (cvec r) +
        (-(H.lsq * (2 - (4 - 2 * ε))) * (2 * DiracModel4.g (cvec ⟨P, 0, 0⟩) (cvec k')) : ℂ) •
          DiracModel4.γ (cvec ⟨P, 0, 0⟩)) * ((1 / 2 : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩))).trace : ℂ) =
        -(16 * (1 - ε) * ((P ^ 2 * (qm - lm) * lm ^ 2 : ℝ) : ℂ)) := by
      rw [add_mul, Matrix.trace_add, T3, add_zero, cvec_plus, T2, g_cvec, g_cvec]
      simp only [r, k', LC.dot, inner_zero_left]
      push_cast
      ring
    have hD : (((-(2 * kh * lm)) ^ 2 + η ^ 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by positivity : (-(2 * kh * lm)) ^ 2 + η ^ 2 ≠ 0)
    have hγ : D4.γ (cvec ⟨1, 0, 0⟩) = DiracModel4.γ (cvec ⟨1, 0, 0⟩) := rfl
    rw [M1, M2, hγ, add_mul, Matrix.trace_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, N1, N2, hP, hq]
    rw [show (realT0 K R l).factorTerm.kin.charge f = K.charge f from rfl]
    unfold rungH rungC1 rungC2 realPre rungG1 rungG2
    rw [neg_sq] at hD ⊢
    rw [← hlm, ← hkh]
    change _ * ((-(photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ K.Q K.i).1 • _ • _ +
      (photonSplit (4 - 2 * ε) ⟨P, 0, 0⟩ ⟨-(x * P), qm, 0⟩ K.Q K.i).2 • _ • _) * _) = _
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    simp only [smul_eq_mul]
    push_cast at hD ⊢
    field_simp
    ring

end DISFact.RegionReal
