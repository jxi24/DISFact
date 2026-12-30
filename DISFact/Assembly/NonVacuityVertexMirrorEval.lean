import DISFact.DimReg.SplitConj
import DISFact.DimReg.SplitReflect
import DISFact.Assembly.NonVacuityLadderCut

/-!
# [P5.V.1.X8.2] The evaluator of a two-loop term does not see the routing, and commutes with conjugation

`LoopProfile`: an exact term `t` with one hard loop `j` and one target loop `k`. Its regulated `l⁺` integrand is a function `Φ` of
the target leg `p = a k` and of the plus momentum `y = s l⁺ + c` of one line; its breakpoints are the points `y ∈ B p`. Then the
value [GE.15] of `t` depends on `B` and `Φ` only [P5.V.1.X8.2f]. So terms on different graphs, with different routings, have the same
value if the profiles agree, and conjugate values at conjugate `ε` if the profiles are conjugate [P5.V.1.X8.2].
-/

namespace DISFact.NonVac

open Complex Filter Set Topology MeasureTheory _root_.DISFact.GE _root_.DISFact.DR
  _root_.DISFact.OrderTwo
open scoped ComplexConjugate

/-! ### Sums over consecutive points of a list -/

/-- **[P5.V.1.X8.2a]** The sum of `g` over the pairs of neighbours of a list. -/
noncomputable def pairSum (g : ℝ → ℝ → ℂ) : List ℝ → ℂ
  | x :: y :: r => g x y + pairSum g (y :: r)
  | _ => 0

/-- **[P5.V.1.X8.2a]** -/
theorem pairSum_eq (g : ℝ → ℝ → ℂ) : ∀ l : List ℝ, ((l.zip l.tail).map fun ab => g ab.1 ab.2).sum = pairSum g l
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    have h := pairSum_eq g (y :: r)
    simp only [List.tail_cons] at h ⊢
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, h, pairSum]

/-- **[P5.V.1.X8.2a]** -/
theorem pairSum_concat (g : ℝ → ℝ → ℂ) (y x : ℝ) : ∀ m : List ℝ, pairSum g (m ++ [y] ++ [x]) = pairSum g (m ++ [y]) + g y x
  | [] => by simp [pairSum]
  | [z] => by simp [pairSum]
  | z :: w :: r => by
    have h := pairSum_concat g y x (w :: r)
    simp only [List.cons_append, pairSum] at h ⊢
    rw [h, add_assoc]

/-- **[P5.V.1.X8.2a]** -/
theorem pairSum_reverse (g : ℝ → ℝ → ℂ) : ∀ l : List ℝ, pairSum g l.reverse = pairSum (fun x y => g y x) l
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    have h := pairSum_reverse g (y :: r)
    rw [List.reverse_cons] at h
    rw [List.reverse_cons, List.reverse_cons, pairSum_concat, h, pairSum, add_comm]

/-- **[P5.V.1.X8.2a]** -/
theorem pairSum_map (g : ℝ → ℝ → ℂ) (φ : ℝ → ℝ) : ∀ l : List ℝ, pairSum g (l.map φ) = pairSum (fun x y => g (φ x) (φ y)) l
  | [] => rfl
  | [_] => rfl
  | x :: y :: r => by
    have h := pairSum_map g φ (y :: r)
    simp only [List.map_cons, pairSum] at h ⊢
    rw [h]

/-- **[P5.V.1.X8.2a]** On a sorted list only gaps without points of the list count. -/
theorem pairSum_congr {g g' : ℝ → ℝ → ℂ} : ∀ {l : List ℝ} (_ : l.Pairwise (· < ·)) (A : Set ℝ) (_ : ∀ b ∈ A, b ∈ l ∨ ∀ x ∈ l, b < x)
    (_ : ∀ x y, x < y → (∀ b ∈ A, b ≤ x ∨ y ≤ b) → g x y = g' x y), pairSum g l = pairSum g' l
  | [], _, _, _, _ => rfl
  | [_], _, _, _, _ => rfl
  | x :: y :: r, hl, A, hA, h => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hl
    obtain ⟨h3, -⟩ := List.pairwise_cons.1 h2
    have ih := pairSum_congr h2 A (fun b hb => ?_) h
    · rw [pairSum, pairSum, ih, h x y (h1 y (by simp)) fun b hb => ?_]
      rcases hA b hb with e | e
      · rcases List.mem_cons.1 e with e | e
        · exact .inl e.le
        · rcases List.mem_cons.1 e with e | e
          · exact .inr e.ge
          · exact .inr (h3 b e).le
      · exact .inl (e x (by simp)).le
    · rcases hA b hb with e | e
      · rcases List.mem_cons.1 e with e | e
        · exact .inr fun z hz => e ▸ h1 z hz
        · exact .inl e
      · exact .inr fun z hz => e z (List.mem_cons_of_mem _ hz)

/-! ### Profiles -/

/-- **[P5.V.1.X8.2b]** The `l⁺` integral [GE.E29d] of a profile `φ` with the breakpoints `B`. -/
noncomputable def profVal (B : Finset ℝ) (φ : ℝ → ℂ) : ℂ :=
  pairSum (fun x y => endpointRegAny (fun u => φ (x + u)) (y - x)) (B.sort (· ≤ ·))

/-- **[P5.V.1.X8.2b]** Conjugation. -/
theorem profVal_conj (B : Finset ℝ) (φ : ℝ → ℂ) : profVal B (fun y => conj (φ y)) = conj (profVal B φ) := by
  unfold profVal
  generalize B.sort (· ≤ ·) = l
  induction l with
  | nil => simp [pairSum]
  | cons x l ih =>
    cases l with
    | nil => simp [pairSum]
    | cons y r => rw [pairSum, pairSum, ih, map_add, ← endpointRegAny_conj]

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P5.V.1.X8.2c] A term with the profile `(B, Φ)`:** target loop `k`, hard loop `j`, target leg `p = a k`, and `y = s l⁺ + c`. -/
structure LoopProfile (t : Term Γ) (k j : Fin Γ.g.loops) (a s : ℤ) (c : ℝ) (B : LF.Momentum → Finset ℝ)
    (Φ : ℂ → ℝ → LF.Momentum → ℝ → ℂ) : Prop where
  ne : k ≠ j
  all : ∀ i, i = k ∨ i = j
  ha : a = 1 ∨ a = -1
  hs : s = 1 ∨ s = -1
  hard : t.hardPlus = none
  pdf : t.kin.pdf = none
  pct : t.pdfCt = none
  ons : onShellInsertion t = false
  shape : hardShape t.route = .one j (Pi.single j 1)
  brk : ∀ (z : {i // i ≠ j} → LF.Momentum) (v : ℝ),
    (∃ y, plusCoeff t j y ≠ 0 ∧ -(t.factorTerm.propMom y (WilsonOne.bpLoops j (withHard j z 0 0))).plus / plusCoeff t j y = v) ↔
      s * v + c ∈ B ((a : ℝ) • z ⟨k, ne⟩)
  val : ∀ (z : {i // i ≠ j} → LF.Momentum) (η : ℝ), 0 < η → ∀ ε : ℂ, ε.re < 0 → ∀ l₀ : ℝ,
    s * l₀ + c ∉ B ((a : ℝ) • z ⟨k, ne⟩) →
      hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε l₀ = Φ ε η ((a : ℝ) • z ⟨k, ne⟩) (s * l₀ + c)

/-- **[P5.V.1.X8.2d]** A sorted list without repetition with the right members is the list of breakpoints [GE.E29b]. -/
theorem breakpoints_eq_of_mem (t : Term Γ) (u : Fin Γ.g.loops) (ℓ : LoopMomenta Γ) {l : List ℝ} (hl : l.Pairwise (· < ·))
    (h : ∀ v : ℝ, (∃ y, plusCoeff t u y ≠ 0 ∧ -(t.factorTerm.propMom y (WilsonOne.bpLoops u ℓ)).plus / plusCoeff t u y = v) ↔
      v ∈ l) : breakpoints t u ℓ = l := by
  unfold breakpoints
  refine List.Perm.eq_of_pairwise' (List.pairwise_insertionSort _ _) (hl.imp le_of_lt) ?_
  refine (List.perm_insertionSort _ _).trans ((List.perm_ext_iff_of_nodup (List.nodup_dedup _) (hl.imp ne_of_lt)).2 fun v => ?_)
  rw [List.mem_dedup, List.mem_map]
  refine Iff.trans ?_ (h v)
  refine exists_congr fun y => and_congr ?_ Iff.rfl
  rw [List.mem_filter, bne_iff_ne]
  exact and_iff_right (List.mem_finRange y)

namespace LoopProfile

variable {t : Term Γ} {k j : Fin Γ.g.loops} {a s : ℤ} {c : ℝ} {B : LF.Momentum → Finset ℝ} {Φ : ℂ → ℝ → LF.Momentum → ℝ → ℂ}

/-- **[P5.V.1.X8.2e] The hard loop** [GE.E29n] of a term with a profile. -/
theorem hardValueOne_eq (F : LoopProfile t k j a s c B Φ) (z : {i // i ≠ j} → LF.Momentum) {η : ℝ} (hη : 0 < η) {ε : ℂ}
    (hε : ε.re < 0) : hardValueOne radialDimReg t j (Pi.single j 1) z η ε =
      profVal (B ((a : ℝ) • z ⟨k, F.ne⟩)) (Φ ε η ((a : ℝ) • z ⟨k, F.ne⟩)) := by
  have hb := F.brk z
  have hv := F.val z η hη ε hε
  rw [hardValueOne_of_none _ _ _ _ _ _ _ (pinPlus_dis _ F.pdf _) F.hard]
  generalize (a : ℝ) • z ⟨k, F.ne⟩ = p at hb hv ⊢
  generalize Φ ε η p = φ at hv ⊢
  have hL : ((B p).sort (· ≤ ·)).Pairwise (· < ·) := Finset.sortedLT_sort (B p) |>.pairwise
  have hm : ∀ b, b ∈ (B p).sort (· ≤ ·) ↔ b ∈ B p := fun b => Finset.mem_sort _
  unfold hardValue profVal
  refine (pairSum_eq (fun x y => endpointRegAny (fun u => hardPlusIntegrand radialDimReg t j (Pi.single j 1) z η ε (x + u)) (y - x))
    _).trans ?_
  rcases F.hs with e | e
  · have e' : (s : ℝ) = 1 := by rw [e]; norm_num
    rw [breakpoints_eq_of_mem t j _ (l := ((B p).sort (· ≤ ·)).map fun b => b - c)
      (hL.map _ fun x y h => sub_lt_sub_right h c) fun v => (hb v).trans ?_, pairSum_map]
    · refine pairSum_congr hL (B p) (fun b hb => .inl ((hm b).2 hb)) fun x y hxy hg => ?_
      rw [show y - c - (x - c) = y - x by ring]
      refine endpointRegAny_congr fun u hu => ?_
      have h1 : (s : ℝ) * (x - c + u) + c = x + u := by rw [e']; ring
      rw [hv _ ?_, h1]
      rw [h1]
      intro hc
      rcases hg _ hc with h | h
      · linarith [hu.1]
      · linarith [hu.2]
    · rw [e', List.mem_map]
      constructor
      · exact fun h => ⟨_, (hm _).2 h, by ring⟩
      · rintro ⟨b, h, rfl⟩
        have := (hm _).1 h
        rwa [one_mul, sub_add_cancel]
  · have e' : (s : ℝ) = -1 := by rw [e]; norm_num
    rw [breakpoints_eq_of_mem t j _ (l := (((B p).sort (· ≤ ·)).map fun b => c - b).reverse)
      (List.pairwise_reverse.2 (hL.map _ fun x y h => sub_lt_sub_left h c)) fun v => (hb v).trans ?_, pairSum_reverse, pairSum_map]
    · refine pairSum_congr hL (B p) (fun b hb => .inl ((hm b).2 hb)) fun x y hxy hg => ?_
      rw [show c - x - (c - y) = y - x by ring, ← endpointRegAny_reflect fun u => φ (x + u)]
      refine endpointRegAny_congr fun u hu => ?_
      have h1 : (s : ℝ) * (c - y + u) + c = x + (y - x - u) := by rw [e']; ring
      rw [hv _ ?_, h1]
      rw [h1]
      intro hc
      rcases hg _ hc with h | h
      · linarith [hu.2]
      · linarith [hu.1]
    · rw [e', List.mem_reverse, List.mem_map]
      constructor
      · exact fun h => ⟨_, (hm _).2 h, by ring⟩
      · rintro ⟨b, h, rfl⟩
        have := (hm _).1 h
        rwa [show -1 * (c - b) + c = b by ring]

/-- **[P5.V.1.X8.2f] The value [GE.15] of a term with a profile**, at every `ε`. Loops, signs and `c` drop out. -/
theorem termEvalD_eq (F : LoopProfile t k j a s c B Φ) (hct : ∀ ε, ctCoeff t ε = 1) (ε : ℂ) :
    termEvalD radialDimReg t ε = FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ)) *
      limCont (fun η ε' => ∫ p, profVal (B p) (Φ ε' η p)) ε := by
  have h1 : termEvalD radialDimReg t ε = termEvalDBare radialDimReg t ε := by simp [termEvalD, F.pct]
  rw [h1]
  unfold termEvalDBare
  simp only [F.pct, F.ons, F.shape, hct, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ite_false, one_mul]
  congr 1
  have key : ∀ z : ℂ, z.re < 0 → ∀ η, 0 < η → (∫ b : {i // i ≠ j} → LF.Momentum, hardValueOne radialDimReg t j (Pi.single j 1) b η z
      ∂pinMeasure fun i : {i // i ≠ j} => pinPlus t i.1) = ∫ p, profVal (B p) (Φ z η p) := fun z hz η hη =>
    (integral_one_loop t F.pdf F.ne F.all _ (fun p => profVal (B ((a : ℝ) • p)) (Φ z η ((a : ℝ) • p)))
      fun b => F.hardValueOne_eq b hη hz).trans (integral_sign_smul F.ha fun p => profVal (B p) (Φ z η p))
  -- two conjugations give the congruence for `η > 0`
  have e1 := limCont_conj (v := fun η z => conj (∫ p, profVal (B p) (Φ (conj z) η p))) (v' := fun η z =>
    ∫ b : {i // i ≠ j} → LF.Momentum, hardValueOne radialDimReg t j (Pi.single j 1) b η z ∂pinMeasure fun i : {i // i ≠ j} => pinPlus t i.1)
    (fun z hz η hη => by rw [conj_conj, conj_conj]; exact key z hz η hη) ε
  have e2 := limCont_conj (v := fun η z => conj (∫ p, profVal (B p) (Φ (conj z) η p))) (v' := fun η z =>
    ∫ p, profVal (B p) (Φ z η p)) (fun z hz η hη => by rw [conj_conj, conj_conj]) ε
  exact e1.trans e2.symm

end LoopProfile

/-- **[P5.V.1.X8.2g]** The coupling factor is real for real `ε`. -/
theorem couplingFactor_conj {μ : ℝ} (hμ : 0 < μ) (ε : ℂ) (n : ℕ) :
    conj (FR.couplingFactor μ (conj ε) n) = FR.couplingFactor μ ε n := by
  unfold FR.couplingFactor
  rw [conj_cpow_ofReal hμ.le, map_mul, conj_conj, map_natCast]

/-- **[P5.V.1.X8.2] Conjugate profiles give conjugate values at conjugate `ε`**, for every `ε`, on any two graphs with the same power of
the coupling. -/
theorem termEvalD_conj_of_profile {Γ' : CutGraph nf} {t : Term Γ} {k j : Fin Γ.g.loops} {a s : ℤ} {c : ℝ} {t' : Term Γ'}
    {k' j' : Fin Γ'.g.loops} {a' s' : ℤ} {c' : ℝ} {B : LF.Momentum → Finset ℝ} {Φ Φ' : ℂ → ℝ → LF.Momentum → ℝ → ℂ}
    (F : LoopProfile t k j a s c B Φ) (F' : LoopProfile t' k' j' a' s' c' B Φ')
    (hΦ : ∀ ε η p y, Φ' ε η p y = conj (Φ (conj ε) η p y)) (hct : ∀ ε, ctCoeff t ε = 1) (hct' : ∀ ε, ctCoeff t' ε = 1)
    (hμ : 0 < t.kin.μ) (hk : t'.kin.μ = t.kin.μ)
    (hn : ∀ ε, FR.couplingFactor t.kin.μ ε (Γ'.g.gPower - 2 * ctOrderSum (Γ := Γ')) =
      FR.couplingFactor t.kin.μ ε (Γ.g.gPower - 2 * ctOrderSum (Γ := Γ))) (ε : ℂ) :
    termEvalD radialDimReg t' ε = conj (termEvalD radialDimReg t (conj ε)) := by
  rw [F.termEvalD_eq hct, F'.termEvalD_eq hct', map_mul, couplingFactor_conj hμ, hk, hn]
  congr 1
  refine limCont_conj (fun z _ η _ => ?_) ε
  rw [← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  dsimp only
  rw [← profVal_conj]
  exact congrArg _ (funext fun y => hΦ z η p y)

/-! ### Two cut lines -/

/-- **[P5.V.1.X8.3a]** The transverse integrand of a two-cut term at `0 < y < X = p⁺ + q⁺`: gluon `(y, v)` and quark on shell. -/
noncomputable def cutInt (qp qm : ℝ) (Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ) (ε : ℂ) (η : ℝ) (p : LF.Momentum) (y : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℂ :=
  RegionReal.loopNorm ε * ((Real.pi ^ 2 / ((p.1 + qp - y) * y) : ℝ) : ℂ) * Pre ε η ρ
    ⟨p.1, (‖v‖ ^ 2 + ρ ^ 2) / (2 * y) + (‖p.2 - v‖ ^ 2 + ρ ^ 2) / (2 * (p.1 + qp - y)) - qm, p.2⟩
    ⟨p.1 + qp - y, (‖p.2 - v‖ ^ 2 + ρ ^ 2) / (2 * (p.1 + qp - y)), p.2 - v⟩ ⟨y, (‖v‖ ^ 2 + ρ ^ 2) / (2 * y), v⟩

/-- **[P5.V.1.X8.3a]** The profile of a two-cut term. -/
noncomputable def cutProf (qp qm : ℝ) (Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ) (ε : ℂ) (η : ℝ) (p : LF.Momentum) (y : ℝ) : ℂ :=
  if 0 < y ∧ y < p.1 + qp then splitDR 2 (cutInt qp qm Pre ε η p y) (FR.transverseDim ε) else 0

/-- **[P5.V.1.X8.3b]** The parallel momentum may be reflected. -/
theorem splitDR_sign {s : ℤ} (hs : s = 1 ∨ s = -1) (f : DRIntegrand 2) : splitDR 2 (fun v ρ => f ((s : ℝ) • v) ρ) = splitDR 2 f := by
  rcases hs with rfl | rfl
  · simp
  · refine Eq.trans (congrArg _ ?_) (splitDR_reflect f)
    funext v ρ
    simp [reflect]

/-- **[P5.V.1.X8.3] A two-cut term [P5.V.1.L5.d1] has the profile [P5.V.1.X8.3a].** -/
theorem CutForm.profile {t : Term Γ} {k j : Fin Γ.g.loops} {hq hg hr : Fin Γ.g.nH} {a s : ℤ} {qp qm : ℝ}
    {Pre : ℂ → ℝ → ℝ → LC → LC → LC → ℂ} (F : CutForm t k j hq hg a s qp qm Pre) (r1 : t.route.loopCoeff hr k = a)
    (r2 : t.route.loopCoeff hr j = -s) (r3 : t.route.qCoeff hr = -t.route.qCoeff hg) :
    LoopProfile t k j a s (t.route.qCoeff hg * qp) (fun p => {0, p.1 + qp, p.1}) (cutProf qp qm Pre) where
  ne := F.ne
  all := F.all
  ha := F.ha
  hs := F.hs
  hard := F.hard
  pdf := F.pdf
  pct := F.pct
  ons := F.ons
  shape := F.shape
  brk z v := by
    refine (F.breakpoint_iff z rfl r1 r2 r3 v).trans ?_
    simp
  val z η hη ε hε l₀ hy := by
    have hε0 : ε ≠ 0 := fun h => by rw [h] at hε; simp at hε
    have e1 : ((a : ℝ) • z ⟨k, F.ne⟩).1 = a * (z ⟨k, F.ne⟩).1 := rfl
    have e2 : ((a : ℝ) • z ⟨k, F.ne⟩).2 = (a : ℝ) • (z ⟨k, F.ne⟩).2 := rfl
    unfold cutProf
    rw [e1]
    split_ifs with h
    · refine Eq.trans ?_ (congrFun (splitDR_sign F.hs _) _)
      unfold hardPlusIntegrand
      refine congrArg (fun f => splitDR 2 f (FR.transverseDim ε)) ?_
      funext v ρ
      rw [F.hardIntegrand_eq z hη hε0 rfl rfl h.1 h.2 v ρ]
      unfold cutInt
      rw [e1, e2, add_sub_cancel_right]
    · exact F.hardPlus_zero z η ε h

/-- **[P5.V.1.X8.3c]** The normalization of a loop. -/
theorem loopNorm_conj (ε : ℂ) : conj (RegionReal.loopNorm (conj ε)) = RegionReal.loopNorm ε := by
  unfold RegionReal.loopNorm
  have h : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h, map_mul, map_inv₀, map_pow, conj_ofReal, conj_cpow_ofReal (by positivity), map_mul, map_ofNat, conj_conj]

/-- **[P5.V.1.X8.3c]** The transverse dimension. -/
theorem transverseDim_conj (ε : ℂ) : FR.transverseDim (conj ε) = conj (FR.transverseDim ε) := by
  simp [FR.transverseDim, map_ofNat]

/-- **[P5.V.1.X8.3d]** Conjugate pre-integrands give conjugate profiles. -/
theorem cutProf_conj {qp qm : ℝ} {Pre Pre' : ℂ → ℝ → ℝ → LC → LC → LC → ℂ}
    (h : ∀ ε η ρ kk c l, Pre' ε η ρ kk c l = conj (Pre (conj ε) η ρ kk c l)) (ε : ℂ) (η : ℝ) (p : LF.Momentum) (y : ℝ) :
    cutProf qp qm Pre' ε η p y = conj (cutProf qp qm Pre (conj ε) η p y) := by
  unfold cutProf
  split_ifs
  · rw [transverseDim_conj, ← splitDR_conj]
    refine congrArg (fun f => splitDR 2 f (FR.transverseDim ε)) ?_
    funext v ρ
    unfold cutInt
    rw [map_mul, map_mul, loopNorm_conj, conj_ofReal, h]
  · simp

end DISFact.NonVac
