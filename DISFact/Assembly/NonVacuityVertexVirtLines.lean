import DISFact.Assembly.NonVacuityLadderCut
import DISFact.Assembly.NonVacuityVertexVirtCont
import DISFact.Assembly.NonVacuityVertexVirtGraph

/-!
# [P5.V.1.X6] The hard loop of the exact virtual vertex cut: breakpoints and the integral over `l⁺`
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR _root_.DISFact.RegionReal _root_.DISFact.CtGraphs
  _root_.DISFact.HardKernelReal

/-- **[P5.V.1.X6.d14]** The lines of the hard loop: gluon `l`, and the quark lines `k - l`, `k + q - l`, up to a sign. -/
structure VirtLines {nf : ℕ} {Γ : CutGraph nf} (t : Term Γ) (k j : Fin Γ.g.loops) (hg h2 h6 : Fin Γ.g.nH) (a s : ℤ) : Prop where
  lines : ∀ h, t.route.loopCoeff h j ≠ 0 → ∃ u : ℤ, (u = 1 ∨ u = -1) ∧
    ((t.route.loopCoeff h k = 0 ∧ t.route.loopCoeff h j = u * s ∧ t.route.qCoeff h = u * t.route.qCoeff hg) ∨
      (t.route.loopCoeff h k = u * a ∧ t.route.loopCoeff h j = -(u * s) ∧ t.route.qCoeff h = u * (1 - t.route.qCoeff hg)) ∨
      (t.route.loopCoeff h k = u * a ∧ t.route.loopCoeff h j = -(u * s) ∧ t.route.qCoeff h = -(u * t.route.qCoeff hg)))
  l2 : t.route.loopCoeff h2 k = a ∧ t.route.loopCoeff h2 j = -s ∧ t.route.qCoeff h2 = 1 - t.route.qCoeff hg
  l6 : t.route.loopCoeff h6 k = a ∧ t.route.loopCoeff h6 j = -s ∧ t.route.qCoeff h6 = -t.route.qCoeff hg

set_option maxHeartbeats 3200000 in
/-- **[P5.V.1.X6.h10]** The lines of the virtual vertex cut on every labelling. -/
theorem VirtForm.virtLines {nf : ℕ} {f : Fin nf} {σV : Equiv.Perm (Fin (vertexG f).g.nV)} {σH : Equiv.Perm (Fin (vertexG f).g.nH)}
    {t : Term ((vertexG f).relabel σV σH)} {k j : Fin (vertexG f).g.loops} {a s : ℤ} {K : Kin nf} {C : ℂ} {dens : LC → ℂ}
    (F : VirtForm (Γ := (vertexG f).relabel σV σH) t k j (σH (9 : Fin 12)) (σH (8 : Fin 12)) a s K C dens) :
    VirtLines (Γ := (vertexG f).relabel σV σH) t k j (σH (8 : Fin 12)) (σH (2 : Fin 12)) (σH (6 : Fin 12)) a s := by
  let R : MomentumRouting (vertexG f) := t.route.unrelabel
  have L : ∀ i, R.loopCoeff (9 : Fin 12) i = R.loopCoeff (0 : Fin 12) i ∧
      R.loopCoeff (2 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i ∧
      R.loopCoeff (6 : Fin 12) i = R.loopCoeff (0 : Fin 12) i - R.loopCoeff (8 : Fin 12) i ∧
      R.loopCoeff (7 : Fin 12) i = -R.loopCoeff (0 : Fin 12) i ∧ R.loopCoeff (4 : Fin 12) i = -R.loopCoeff (1 : Fin 12) i ∧
      R.loopCoeff (10 : Fin 12) i = -R.loopCoeff (2 : Fin 12) i ∧ R.loopCoeff (3 : Fin 12) i = -R.loopCoeff (6 : Fin 12) i ∧
      R.loopCoeff (5 : Fin 12) i = -R.loopCoeff (9 : Fin 12) i ∧ R.loopCoeff (11 : Fin 12) i = -R.loopCoeff (8 : Fin 12) i ∧
      R.loopCoeff (1 : Fin 12) i = -R.loopCoeff (0 : Fin 12) i := fun i => by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_loop f R i
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p5 := pr 5
    have p8 := pr 8
    simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4 ⊢
    omega
  have hq9 : R.qCoeff (9 : Fin 12) = 1 := F.cq
  have M : R.qCoeff (2 : Fin 12) = 1 - R.qCoeff (8 : Fin 12) ∧ R.qCoeff (6 : Fin 12) = -R.qCoeff (8 : Fin 12) ∧
      R.qCoeff (10 : Fin 12) = -R.qCoeff (2 : Fin 12) ∧ R.qCoeff (3 : Fin 12) = -R.qCoeff (6 : Fin 12) ∧
      R.qCoeff (11 : Fin 12) = -R.qCoeff (8 : Fin 12) := by
    obtain ⟨pr, v0, v1, v2, v3, v4⟩ := flow_q f R
    have p0 := pr 0
    have p1 := pr 1
    have p2 := pr 2
    have p3 := pr 3
    have p5 := pr 5
    have p8 := pr 8
    simp at p0 p1 p2 p3 p5 p8 v0 v1 v2 v3 v4 hq9 ⊢
    omega
  have ck : R.loopCoeff (9 : Fin 12) k = a := F.ck
  have cj : R.loopCoeff (9 : Fin 12) j = 0 := F.one.cu
  have gk : R.loopCoeff (8 : Fin 12) k = 0 := F.gk
  have gj : R.loopCoeff (8 : Fin 12) j = s := F.gj
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := L k
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := L j
  obtain ⟨m1, m2, m3, m4, m5⟩ := M
  have hall : ∀ x : Fin 12, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 := by
    decide
  refine ⟨fun h hh => ?_, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := σH.surjective h
    change R.loopCoeff x j ≠ 0 at hh
    change ∃ u : ℤ, (u = 1 ∨ u = -1) ∧ ((R.loopCoeff x k = 0 ∧ R.loopCoeff x j = u * s ∧ R.qCoeff x = u * R.qCoeff (8 : Fin 12)) ∨
      (R.loopCoeff x k = u * a ∧ R.loopCoeff x j = -(u * s) ∧ R.qCoeff x = u * (1 - R.qCoeff (8 : Fin 12))) ∨
      (R.loopCoeff x k = u * a ∧ R.loopCoeff x j = -(u * s) ∧ R.qCoeff x = -(u * R.qCoeff (8 : Fin 12))))
    rcases hall x with e | e | e | e | e | e | e | e | e | e | e | e <;> subst e <;>
      first
        | (exfalso; omega)
        | (refine ⟨1, Or.inl rfl, ?_⟩; omega)
        | (refine ⟨-1, Or.inr rfl, ?_⟩; omega)
  · change R.loopCoeff (2 : Fin 12) k = a; omega
  · change R.loopCoeff (2 : Fin 12) j = -s; omega
  · exact m1
  · change R.loopCoeff (6 : Fin 12) k = a; omega
  · change R.loopCoeff (6 : Fin 12) j = -s; omega
  · exact m2

variable {nf : ℕ} {Γ : CutGraph nf} {t : Term Γ} {k j : Fin Γ.g.loops} {hc hg h2 h6 : Fin Γ.g.nH} {a s : ℤ} {K : Kin nf} {C : ℂ}
  {dens : LC → ℂ}

/-- **[P5.V.1.X6.h11]** The breakpoints of the hard loop: `l⁺ = 0`, `K⁺`, `k⁺`. -/
theorem VirtForm.breakpoint_iff (F : VirtForm t k j hc hg a s K C dens) (H : VirtLines t k j hg h2 h6 a s)
    (z : {i // i ≠ j} → LF.Momentum) (v : ℝ) :
    (∃ y, plusCoeff t j y ≠ 0 ∧ -(t.factorTerm.propMom y (WilsonOne.bpLoops j (withHard j z 0 0))).plus / plusCoeff t j y = v) ↔
      (s * v + t.route.qCoeff hg * K.q.plus = 0 ∨ s * v + t.route.qCoeff hg * K.q.plus = a * (z ⟨k, F.one.ne⟩).1 + K.q.plus ∨
        s * v + t.route.qCoeff hg * K.q.plus = a * (z ⟨k, F.one.ne⟩).1) := by
  have ne := F.one.ne
  have hP : ∀ h L, t.propMom h L = lineMomentum t.route t.kin.q h L := fun h L => by
    unfold Term.propMom
    rw [F.lsub]
    exact congrArg _ (funext fun i => by simp only [MomSub.id_apply])
  have hc' : ∀ h, plusCoeff t j h = t.route.loopCoeff h j := fun h => by
    unfold plusCoeff
    dsimp only
    rw [hP, hP, lineMomentum_two _ _ _ ne F.one.all, lineMomentum_two _ _ _ ne F.one.all]
    simp [ne]
  have hv : ∀ h, (t.factorTerm.propMom h (WilsonOne.bpLoops j (withHard j z 0 0))).plus =
      t.route.loopCoeff h k * (z ⟨k, ne⟩).1 + t.route.qCoeff h * K.q.plus := fun h => by
    rw [F.exact, hP, lineMomentum_two _ _ _ ne F.one.all, F.kin]
    simp [WilsonOne.bpLoops, withHard, ne]
  have hs0 : (s : ℝ) ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> norm_num
  have hsz : s ≠ 0 := by rcases F.hs with e | e <;> rw [e] <;> decide
  have hs1 : (-(s : ℝ)) ≠ 0 := neg_ne_zero.2 hs0
  constructor
  · rintro ⟨h, h1, h2⟩
    rw [hc'] at h1 h2
    rw [hv] at h2
    have h1' : t.route.loopCoeff h j ≠ 0 := fun e => h1 (by rw [e]; simp)
    rw [div_eq_iff h1] at h2
    obtain ⟨u, hu, ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩⟩ := H.lines h h1' <;> rw [c1, c2, c3] at h2 <;> push_cast at h2
    · left
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
    · right; left
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
    · right; right
      rcases hu with e | e <;> rw [e] at h2 <;> push_cast at h2 <;> linarith
  · rintro (h | h | h)
    · refine ⟨hg, by rw [hc', F.gj]; exact hs0, ?_⟩
      rw [hc', hv, F.gk, F.gj, div_eq_iff hs0]
      push_cast; linarith
    · refine ⟨h2, by rw [hc', H.l2.2.1]; exact_mod_cast neg_ne_zero.2 hsz, ?_⟩
      rw [hc', hv, H.l2.1, H.l2.2.1, H.l2.2.2]
      push_cast
      rw [div_eq_iff hs1]
      linarith
    · refine ⟨h6, by rw [hc', H.l6.2.1]; exact_mod_cast neg_ne_zero.2 hsz, ?_⟩
      rw [hc', hv, H.l6.1, H.l6.2.1, H.l6.2.2]
      push_cast
      rw [div_eq_iff hs1]
      linarith

/-- **[P5.V.1.X6.h12]** Continuity of the `τ` integral in a parameter, at finite `η`. -/
theorem continuous_virtTau {G : ℝ → ℝ → ℂ} (hG : Continuous fun q : ℝ × ℝ => G q.1 q.2) {c₁ c₂ Δ₁ Δ₂ : ℝ → ℝ}
    (h1 : Continuous c₁) (h2 : Continuous c₂) (h3 : Continuous Δ₁) (h4 : Continuous Δ₂) (T : ℝ) {η : ℝ} (hη : 0 < η) (w : ℂ) :
    Continuous fun l => virtTau (G l) (c₁ l) (c₂ l) (Δ₁ l) (Δ₂ l) T η w := by
  unfold virtTau
  simp only [← integral_Icc_eq_integral_Ioo]
  refine continuous_parametric_integral_of_continuous (f := fun (l τ : ℝ) => G l ((τ * c₁ l + (1 - τ) * c₂ l) * T) *
    (((τ * Δ₁ l + (1 - τ) * Δ₂ l + τ * (1 - τ) * (c₁ l - c₂ l) ^ 2 * T : ℝ) : ℂ) - η * I) ^ w) ?_ isCompact_Icc
  refine Continuous.mul (hG.comp (f := fun q : ℝ × ℝ => (q.1, (q.2 * c₁ q.1 + (1 - q.2) * c₂ q.1) * T)) (by fun_prop)) ?_
  refine Continuous.cpow (by fun_prop) continuous_const fun q => Or.inr ?_
  rw [sub_im, ofReal_im]
  simp [hη.ne']

/-- **[P5.V.1.X6.h13a]** The regional value is continuous in its parameters at finite `η`. -/
theorem continuous_virtReg (A B ε : ℂ) (Pp Pm p km Kp Km T e₁ e₂ : ℝ) {η : ℝ} (hη : 0 < η)
    {lp h s₀ s₁ b₁ b₂ c₁ c₂ Δ₁ Δ₂ r σ : ℝ → ℝ} (h1 : Continuous lp) (h2 : Continuous h) (h3 : Continuous s₀) (h4 : Continuous s₁)
    (h5 : Continuous b₁) (h6 : Continuous b₂) (h7 : Continuous c₁) (h8 : Continuous c₂) (h9 : Continuous Δ₁) (h10 : Continuous Δ₂)
    (h11 : Continuous r) (h12 : Continuous σ) :
    Continuous fun l => virtReg A B ε Pp Pm p km Kp Km T (lp l) (h l) (s₀ l) (s₁ l) e₁ (b₁ l) e₂ (b₂ l) (c₁ l) (c₂ l) (Δ₁ l) (Δ₂ l)
      (r l) (σ l) η := by
  have hG : Continuous fun q : ℝ × ℝ => virtQ A B ε Pp Pm p km Kp Km T (lp q.1) (h q.1) (s₀ q.1) (s₁ q.1) e₁ (b₁ q.1) (q.2 : ℂ) +
      η * I * virtFS A B ε Pp Pm Kp Km :=
    (continuous_virtQ A B Pp Pm (ε := fun _ => ε) (p := fun _ => p) (km := fun _ => km) (Kp := fun _ => Kp) (Km := fun _ => Km)
      (T := fun _ => T) (e₁ := fun _ => e₁) continuous_const continuous_const continuous_const continuous_const continuous_const
      continuous_const (h1.comp continuous_fst) (h2.comp continuous_fst) (h3.comp continuous_fst) (h4.comp continuous_fst) continuous_const
      (h5.comp continuous_fst) (continuous_ofReal.comp continuous_snd)).add continuous_const
  have t1 := continuous_virtTau (G := fun l t => virtQ A B ε Pp Pm p km Kp Km T (lp l) (h l) (s₀ l) (s₁ l) e₁ (b₁ l) (t : ℂ) +
      η * I * virtFS A B ε Pp Pm Kp Km) hG h7 h8 h9 h10 T hη (-1 - ε)
  have t2 := continuous_virtTau (G := fun _ _ => 1) continuous_const h7 h8 h9 h10 T hη (-ε)
  have q2 := continuous_virtQ2 A B Pp Pm (ε := fun _ => ε) (p := fun _ => p) (km := fun _ => km) (Kp := fun _ => Kp) (Km := fun _ => Km)
      (T := fun _ => T) (e₁ := fun _ => e₁) continuous_const continuous_const continuous_const continuous_const continuous_const
      continuous_const h1 h2 h3 h4 continuous_const h5
  have w := continuous_virtW A B Pp Pm (ε := fun _ => ε) (p := fun _ => p) (km := fun _ => km) (Kp := fun _ => Kp) (Km := fun _ => Km)
      (T := fun _ => T) (e₁ := fun _ => e₁) (e₂ := fun _ => e₂) continuous_const continuous_const continuous_const continuous_const
      continuous_const continuous_const h1 h2 h3 h4 continuous_const h5 continuous_const h6
      (t := fun l => ((c₂ l * T : ℝ) : ℂ)) (continuous_ofReal.comp (h8.mul continuous_const))
  have cp : Continuous fun l => ((Δ₂ l : ℂ) - η * I) ^ (-ε) :=
    ((continuous_ofReal.comp h10).sub continuous_const).cpow continuous_const fun l => Or.inr (by
      change ((Δ₂ l : ℂ) - η * I).im ≠ 0
      rw [sub_im, ofReal_im]; simp [hη.ne'])
  unfold virtReg
  exact ((continuous_ofReal.comp h11).mul ((continuous_const.mul t1).add (continuous_const.mul ((continuous_const.mul q2).mul t2)))).add
    (continuous_const.mul (((continuous_ofReal.comp h12).mul w).mul cp))

/-- **[P5.V.1.X6.h13]** Both regional values are continuous in `l⁺` at finite `η`. -/
theorem continuous_virtL_virtH (A B ε : ℂ) (Pp Pm X qm p T : ℝ) {η : ℝ} (hη : 0 < η) :
    (Continuous fun lp => virtL A B ε Pp Pm X qm p T lp η) ∧ Continuous fun lp => virtH A B ε Pp Pm X qm p T lp η := by
  constructor
  · exact continuous_virtReg A B ε Pp Pm p (T / (2 * (p - X)) - qm) (p - X) (T / (2 * (p - X))) T (1 / p) (1 / (p - X)) hη
      (lp := fun lp => lp) (h := fun lp => 2 * lp) (s₀ := fun _ => 0) (s₁ := fun _ => 0)
      (b₁ := fun lp => -(lp / p * T + (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) / (2 * p))
      (b₂ := fun lp => -(lp / (p - X) * T) / (2 * (p - X))) (c₁ := fun lp => lp / p) (c₂ := fun lp => lp / (p - X))
      (Δ₁ := fun lp => lp / p * (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) (Δ₂ := fun _ => 0)
      (r := fun lp => lp / (2 * p * (p - X))) (σ := fun _ => 1 / (4 * p * (p - X)))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)
  · exact continuous_virtReg A B ε Pp Pm p (T / (2 * (p - X)) - qm) (p - X) (T / (2 * (p - X))) T (1 / p) 0 hη
      (lp := fun lp => lp) (h := fun lp => -(2 * (p - lp)))
      (s₀ := fun lp => 2 * (p - lp) * (T / (2 * (p - X)) - qm) - T) (s₁ := fun _ => 2)
      (b₁ := fun lp => -(lp / p * T + (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm))) / (2 * p))
      (b₂ := fun lp => T / (2 * (p - X)) - qm + (1 - (p - lp) / X) * qm) (c₁ := fun lp => lp / p) (c₂ := fun _ => 1)
      (Δ₁ := fun lp => lp / p * (1 - lp / p) * (T - 2 * p * (T / (2 * (p - X)) - qm)))
      (Δ₂ := fun lp => (p - lp) / X * (1 - (p - lp) / X) * (2 * X * qm))
      (r := fun lp => (p - lp) / (2 * p * X)) (σ := fun _ => -(1 / (4 * p * X)))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
      (by fun_prop) (by fun_prop) (by fun_prop)

/-- **[P5.V.1.X6.d15]** The hard loop without the common factor: the two regions of `l⁺`. -/
noncomputable def virtHard (A B ε : ℂ) (Pp Pm X qm p T η : ℝ) : ℂ :=
  (∫ lp in (0 : ℝ)..(p - X), virtL A B ε Pp Pm X qm p T lp η) + ∫ lp in (p - X)..p, virtH A B ε Pp Pm X qm p T lp η

set_option maxHeartbeats 1600000 in
/-- **[P5.V.1.X6.4] The value of the hard loop** at finite `η`, on every labelling. -/
theorem VirtForm.hardValueOne_eq (F : VirtForm t k j hc hg a s K C dens) (H : VirtLines t k j hg h2 h6 a s)
    (hP : K.projectorP.perp = 0) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ}
    (hη : 0 < η) {ε : ℂ} (hε : ε ≠ 0) (hε1 : ‖ε‖ < 1 / 2) {p X : ℝ}
    {kT : EuclideanSpace ℝ (Fin 2)} (hpp : a * (z ⟨k, F.one.ne⟩).1 = p) (hkT : (a : ℝ) • (z ⟨k, F.one.ne⟩).2 = kT)
    (hX : K.q.plus = -X) (hX0 : 0 < X) :
    hardValueOne radialDimReg t j (Pi.single j 1) z η ε = if 0 < p - X then
      virtCom C ε (dens ⟨p, ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus, kT⟩) (p - X) *
        virtHard (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1 (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε
          K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) η else 0 := by
  have hpin : pinPlus t j = none := pinPlus_dis _ F.pdf _
  have hbp := F.breakpoint_iff H z
  rw [hardValueOne_of_none _ _ _ _ _ _ _ hpin F.hard]
  unfold hardValue endpointDR
  rw [hpp, hX] at hbp
  set d := (t.route.qCoeff hg : ℝ) * -X with hd
  split_ifs with h0
  swap
  · have hz : ∀ lp, hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε lp = 0 := fun lp => by
      unfold hardPlusIntegrand
      refine Eq.trans (congrArg _ ?_) (NonVac.radialDimReg_integral_zero _ 2)
      funext v ρ
      rw [F.hardIntegrand_eq z η hε lp v ρ, hpp, hX, ← sub_eq_add_neg]
      simp only [LF.cutFactor, ite_eq_right h0, ofReal_zero, mul_zero, zero_mul]
    simp only [hz, endpointRegAny_zero_fun]
    exact List.sum_eq_zero fun x hx => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx
      rfl
  have hV := fun (l₀ lp : ℝ) (hl : s * l₀ + d = lp) => F.hardPlus_eq hP z hη hε hε1 l₀ hpp hkT hX hX0 h0 (lp := lp)
    (by rw [hX]; exact hl)
  dsimp only at hV
  obtain ⟨cL, cH⟩ := continuous_virtL_virtH (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) hη
  set c := virtCom C ε (dens ⟨p, ‖kT‖ ^ 2 / (2 * (p - X)) - K.q.minus, kT⟩) (p - X)
  set L := fun lp => virtL (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) lp η with hL
  set U := fun lp => virtH (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
    (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) lp η with hU
  have hT : ∀ {φ G : ℝ → ℂ} {Y : ℝ}, 0 < Y → Continuous G → (∀ x ∈ Ioo (0 : ℝ) Y, φ x = G x) →
      endpointRegAny φ Y = ∫ x in (0 : ℝ)..Y, G x := fun {φ G Y} hY hG h => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc 0 Y) hG.continuousOn
    exact CutForm.endpoint_eq hY h hG.continuousOn fun x hx => hM x (Ioo_subset_Icc_self hx)
  have hR : c * virtHard (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).1
      (photonSplit (4 - 2 * ε) K.projectorP K.q K.Q K.i).2 ε K.projectorP.plus K.projectorP.minus X K.q.minus p (‖kT‖ ^ 2) η =
      (∫ x in (0 : ℝ)..(p - X), c * L x) + ∫ x in (p - X)..p, c * U x := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add]; rfl
  rw [hR]
  rcases F.hs with e | e
  · have e' : (s : ℝ) = 1 := by rw [e]; norm_num
    rw [CutForm.breakpoints_eq_three t j _ (b₁ := -d) (b₂ := -d + (p - X)) (b₃ := -d + p) (by linarith) (by linarith) fun v =>
      (hbp v).trans (by
        rw [e']
        constructor <;> rintro (h | h | h)
        all_goals first | (left; linarith) | (right; left; linarith) | (right; right; linarith))]
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show -d + (p - X) - -d = p - X by ring]
      exact hT h0 (continuous_const.mul cL) fun x hx => (hV (-d + x) x (by rw [e']; ring)).1 hx.1 hx.2
    · rw [show -d + p - (-d + (p - X)) = X by ring]
      rw [hT (G := fun x => c * U (p - X + x)) hX0 (continuous_const.mul (cH.comp (by fun_prop)))
        fun x hx => (hV (-d + (p - X) + x) (p - X + x) (by rw [e']; ring)).2 (by linarith [hx.1]) (by linarith [hx.2])]
      rw [intervalIntegral.integral_comp_add_left (fun x => c * U x) (p - X)]
      congr 1 <;> ring
  · have e' : (s : ℝ) = -1 := by rw [e]; norm_num
    rw [CutForm.breakpoints_eq_three t j _ (b₁ := d - p) (b₂ := d - (p - X)) (b₃ := d) (by linarith) (by linarith) fun v =>
      (hbp v).trans (by
        rw [e']
        constructor <;> rintro (h | h | h)
        all_goals first | (left; linarith) | (right; left; linarith) | (right; right; linarith))]
    simp only [List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [add_comm]
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [show d - (d - (p - X)) = p - X by ring]
      rw [hT (G := fun x => c * L (p - X - x)) h0 (continuous_const.mul (cL.comp (by fun_prop)))
        fun x hx => (hV (d - (p - X) + x) (p - X - x) (by rw [e']; ring)).1 (by linarith [hx.2]) (by linarith [hx.1])]
      rw [intervalIntegral.integral_comp_sub_left (fun x => c * L x) (p - X)]
      congr 1 <;> ring
    · rw [show d - (p - X) - (d - p) = X by ring]
      rw [hT (G := fun x => c * U (p - x)) hX0 (continuous_const.mul (cH.comp (by fun_prop)))
        fun x hx => (hV (d - p + x) (p - x) (by rw [e']; ring)).2 (by linarith [hx.2]) (by linarith [hx.1])]
      rw [intervalIntegral.integral_comp_sub_left (fun x => c * U x) p]
      congr 1 <;> ring

end DISFact.NonVac
