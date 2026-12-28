import DISFact.Assembly.HardKernelAntiWord
import DISFact.Graphs.PartonicQuarkChain

/-!
# Reversed words in the flat pipeline (P4.h13.h)

The matrix [GE.E24g] of a word without `l̸_T` and with one Lorentz pair, or with two disjoint pairs, in terms of [P4.h13.c3]. With the
nested and the crossed word this gives: a word with an odd number of Dirac matrices and the reversed word have the same trace against one slash.
-/

namespace DISFact.HardKernelAnti

open Chain DiracModel4

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.h1]** The contraction [P4.h13.c3] is the model's sandwich. -/
theorem sw_eq_swLin (d : ℂ) (M : List (Fin 4 → ℂ)) : sw d M = swLin (DiracModelD.rules d) (sl M) := by
  induction M using List.reverseRecOn with
  | nil => rw [sw_nil, sl_nil, swLin_one, Algebra.algebraMap_eq_smul_one]
  | append_singleton M x ih => rw [sw_snoc, sl_snoc, swLin_mul_slash, ih]

/-- **[P4.h13.h2]** Slashed vectors as atoms. -/
def av (l : List (Fin 4 → ℂ)) : List (Atom (Fin 4 → ℂ)) := l.map Atom.vec

/-- **[P4.h13.h2]** The value of a word of slashes. -/
theorem wordEnv_av (d : ℂ) (l : List (Fin 4 → ℂ)) : wordEnv (DiracModelD.rules d) (fun _ => 0) 0 (av l) = sl l := by
  simp only [wordEnv, av, sl, List.map_map]
  rfl

/-- **[P4.h13.h2]** A word of slashes has no labels. -/
theorem labelFree_av (l : List (Fin 4 → ℂ)) : labelFree (av l) = true := by simp [labelFree, av]

/-- **[P4.h13.h2]** The list of labels of a word of slashes is empty. -/
theorem label_av (l : List (Fin 4 → ℂ)) : (av l).filterMap Atom.label? = [] := by
  simp [av, List.filterMap_map, Function.comp_def, Atom.label?]

/-- **[P4.h13.h2]** A word of slashes has no `LT` atoms. -/
theorem ltCount_av (l : List (Fin 4 → ℂ)) : (av l).countP Atom.isLT = 0 := by
  simp [av, List.countP_map, Function.comp_def, Atom.isLT]

/-- **[P4.h13.h2]** The search for a label passes over slashes. -/
theorem splitAux_av (n : ℕ) (l : List (Fin 4 → ℂ)) (s : List (Atom (Fin 4 → ℂ))) :
    splitAux n (av l ++ .idx n :: s) = some (av l, s) := by
  induction l with
  | nil => simp [av, splitAux, Atom.hasLabel]
  | cons x l ih =>
    change splitAux n (.vec x :: (av l ++ .idx n :: s)) = some (.vec x :: av l, s)
    simp [splitAux, Atom.hasLabel, ih]

/-- **[P4.h13.h2]** Label elimination does not change a word of slashes. -/
theorem elimN_av (d : ℂ) (k : ℕ) (c : ℂ) (l : List (Fin 4 → ℂ)) : elimN d k (c, av l) = [(c, av l)] := by
  cases k with
  | zero => rfl
  | succ k => simp [elimN, pickLabel, label_av, innermost]

/-- **[P4.h13.h2]** The terms of a reduced pair are words of slashes. -/
theorem cpair_av (d : ℂ) (M : List (Fin 4 → ℂ)) : ∀ t ∈ cpair d (av M), ∃ l, t.2 = av l := by
  induction M using List.reverseRecOn with
  | nil => intro t ht; simp [cpair, cpairRev, av] at ht; exact ⟨[], by rw [ht]; rfl⟩
  | append_singleton M x ih =>
    intro t ht
    have e : cpair d (av (M ++ [x])) = (2, .vec x :: av M) :: (cpair d (av M)).map fun t => (-t.1, t.2 ++ [.vec x]) := by
      simp [cpair, av, cpairRev]
    rw [e] at ht
    rcases List.mem_cons.1 ht with rfl | ht
    · exact ⟨x :: M, rfl⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨l, hl⟩ := ih u hu
      exact ⟨l ++ [x], by simp [hl, av]⟩

/-- **[P4.h13.h3]** One step of the elimination at the first pair, when its interior has no label. -/
theorem elimN_pair (d : ℂ) (k n : ℕ) (c : ℂ) (L M : List (Fin 4 → ℂ)) (R : List (Atom (Fin 4 → ℂ))) :
    elimN d (k + 1) (c, av L ++ .idx n :: (av M ++ .idx n :: R)) =
      (cpair d (av M)).flatMap fun t => elimN d k (c * t.1, av L ++ t.2 ++ R) := by
  have hp : pickLabel (av L ++ .idx n :: (av M ++ .idx n :: R)) = some n := by
    simp [pickLabel, List.filterMap_append, label_av, Atom.label?, innermost]
  simp only [elimN, hp, elimTerm, splitPair, splitAux_av, Option.map_some, List.flatMap_map]

/-- **[P4.h13.h4]** The value of a list of terms, one summand per term of a pair. -/
theorem fsum_pair (d : ℂ) (M : List (Fin 4 → ℂ)) (F : FTerm (Fin 4 → ℂ) → List (FTerm (Fin 4 → ℂ))) (c : ℂ)
    (A B : Matrix (Fin 4) (Fin 4) ℂ)
    (h : ∀ t ∈ cpair d (av M), fsum (DiracModelD.rules d) (fun _ => 0) 0 (F t) =
      (c * t.1) • (A * wordEnv (DiracModelD.rules d) (fun _ => 0) 0 t.2 * B)) :
    fsum (DiracModelD.rules d) (fun _ => 0) 0 ((cpair d (av M)).flatMap F) = c • (A * sw d M * B) := by
  have hs := fsum_cpair_rules d (fun _ => 0) 0 (av M)
  rw [wordEnv_av, ← sw_eq_swLin] at hs
  rw [← hs]
  generalize cpair d (av M) = ts at h
  induction ts with
  | nil => simp [fsum]
  | cons t ts ih =>
    rw [List.flatMap_cons, fsum_append, h t (by simp), ih fun u hu => h u (by simp [hu]), fsum_cons]
    simp only [mul_add, add_mul, smul_add, mul_smul_comm, smul_mul_assoc, smul_smul]

/-- **[P4.h13.h5]** The value [GE.E24g] of a word without `l̸_T` whose reduction has no label left. -/
theorem flatMatD_eq_fsum (H : GE.HardSplit Γ) (d C : ℂ) (hC : C ≠ 0) {w : List (Atom (Fin 4 → ℂ))} (hw : ltCount w = 0)
    (hf : ∀ t ∈ elimN d w.length (C, w), labelFree t.2 = true) :
    GE.flatMatD H d [(C, w)] = fsum (DiracModelD.rules d) (fun _ => 0) 0 (elimN d w.length (C, w)) := by
  have ha : ((elimN d w.length (C, w) ++ []).all fun t => labelFree t.2) = true := by
    rw [List.append_nil]; exact List.all_eq_true.2 hf
  have h0 : (toWord ([] : List (FTerm (Fin 4 → ℂ)))).eval (DiracModelD.rules d) = 0 := by
    rw [eval_toWord _ (fun _ => 0) 0 _ (by simp)]; simp [fsum]
  have e1 : uncrossSplit FourD.nP FourD.nM d [(C, w)] = some (elimN d w.length (C, w), []) := by
    simp only [uncrossSplit, cdrTerm, hw, ite_true, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind, Option.bind_some,
      List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_cons, List.flatMap_nil]
    simpa using hf
  have e2 : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d [(C, w)] = some (elimN d w.length (C, w), []) := by
    simp only [uncrossSplitEps, cdrTermEps, hw, ite_true, List.mapM_cons, List.mapM_nil, Option.pure_def, Option.bind_eq_bind,
      Option.bind_some, List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_cons, List.flatMap_nil]
    simpa using hf
  have hF : ([(C, w)].filter fun t => decide (t.1 ≠ 0)) = [(C, w)] := by simp [hC]
  unfold GE.flatMatD
  simp only [hF, e1, e2, ite_self]
  rw [h0, smul_zero, add_zero, eval_toWord _ (fun _ => 0) 0 _ hf]

/-- **[P4.h13.h6]** A word with coefficient `0`. -/
theorem flatMatD_zero (H : GE.HardSplit Γ) (d : ℂ) (w : List (Atom (Fin 4 → ℂ))) : GE.flatMatD H d [(0, w)] = 0 := by
  cases hx : H.extra <;>
    simp [GE.flatMatD, hx, uncrossSplit, uncrossSplitEps, toWord, wsum, LPoly.zeroW]

/-- **[P4.h13.h6]** A word of slashes. -/
theorem flatMatD_av (H : GE.HardSplit Γ) (d C : ℂ) (L : List (Fin 4 → ℂ)) : GE.flatMatD H d [(C, av L)] = C • sl L := by
  by_cases hC : C = 0
  · rw [hC, flatMatD_zero, zero_smul]
  rw [flatMatD_eq_fsum H d C hC (ltCount_av L) (by rw [elimN_av]; simp [labelFree_av]), elimN_av]
  simp [fsum, wordEnv_av]

/-- **[P4.h13.h7]** Label elimination for one contracted pair. -/
theorem elimN_one (d : ℂ) (k n : ℕ) (c : ℂ) (L M R : List (Fin 4 → ℂ)) :
    (∀ t ∈ elimN d (k + 1) (c, av L ++ .idx n :: (av M ++ .idx n :: av R)), labelFree t.2 = true) ∧
    fsum (DiracModelD.rules d) (fun _ => 0) 0 (elimN d (k + 1) (c, av L ++ .idx n :: (av M ++ .idx n :: av R))) =
      c • (sl L * sw d M * sl R) := by
  have key : ∀ t ∈ cpair d (av M), ∃ l, t.2 = av l ∧
      elimN d k (c * t.1, av L ++ t.2 ++ av R) = [(c * t.1, av (L ++ l ++ R))] := by
    intro t ht
    obtain ⟨l, hl⟩ := cpair_av d M t ht
    have e : av L ++ t.2 ++ av R = av (L ++ l ++ R) := by simp [hl, av]
    exact ⟨l, hl, by rw [e, elimN_av]⟩
  rw [elimN_pair]
  constructor
  · intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨l, -, h⟩ := key u hu
    rw [h, List.mem_singleton] at ht
    rw [ht]; exact labelFree_av _
  · refine fsum_pair d M _ c _ _ fun t ht => ?_
    obtain ⟨l, hl, h⟩ := key t ht
    rw [h, hl, wordEnv_av]
    simp [fsum, wordEnv_av, sl_append, mul_assoc]

/-- **[P4.h13.h7]** A word with one pair. -/
theorem flatMatD_one (H : GE.HardSplit Γ) (d C : ℂ) (n : ℕ) (L M R : List (Fin 4 → ℂ)) :
    GE.flatMatD H d [(C, av L ++ .idx n :: (av M ++ .idx n :: av R))] = C • (sl L * sw d M * sl R) := by
  by_cases hC : C = 0
  · rw [hC, flatMatD_zero, zero_smul]
  have hl : (av L ++ .idx n :: (av M ++ .idx n :: av R)).length = (L.length + M.length + R.length + 1) + 1 := by
    simp [av]; omega
  have h := elimN_one d (L.length + M.length + R.length + 1) n C L M R
  rw [flatMatD_eq_fsum H d C hC ?_ (by rw [hl]; exact h.1), hl, h.2]
  simp [ltCount, List.countP_append, ltCount_av, Atom.isLT]

/-- **[P4.h13.h8]** A word with two disjoint pairs. -/
theorem flatMatD_two (H : GE.HardSplit Γ) (d C : ℂ) (m n : ℕ) (L M R M' R' : List (Fin 4 → ℂ)) :
    GE.flatMatD H d [(C, av L ++ .idx m :: (av M ++ .idx m :: (av R ++ .idx n :: (av M' ++ .idx n :: av R'))))] =
      C • (sl L * sw d M * (sl R * sw d M' * sl R')) := by
  by_cases hC : C = 0
  · rw [hC, flatMatD_zero, zero_smul]
  set k := L.length + M.length + R.length + M'.length + R'.length + 2
  have hl : (av L ++ .idx m :: (av M ++ .idx m :: (av R ++ .idx n :: (av M' ++ .idx n :: av R')))).length = (k + 1) + 1 := by
    simp [av, k]; omega
  have key : ∀ t ∈ cpair d (av M), ∃ l, t.2 = av l ∧ av L ++ t.2 ++ (av R ++ .idx n :: (av M' ++ .idx n :: av R')) =
      av (L ++ l ++ R) ++ .idx n :: (av M' ++ .idx n :: av R') := by
    intro t ht
    obtain ⟨l, hl⟩ := cpair_av d M t ht
    exact ⟨l, hl, by simp [hl, av]⟩
  rw [flatMatD_eq_fsum H d C hC ?_ ?_, hl, elimN_pair]
  · refine fsum_pair d M _ C _ _ fun t ht => ?_
    obtain ⟨l, hl, h⟩ := key t ht
    rw [h, (elimN_one d k n _ _ _ _).2, hl, wordEnv_av, sl_append, sl_append]
    simp only [mul_assoc]
  · simp [ltCount, List.countP_append, ltCount_av, Atom.isLT]
  · rw [hl, elimN_pair]
    intro t ht
    obtain ⟨u, hu, ht⟩ := List.mem_flatMap.1 ht
    obtain ⟨l, -, h⟩ := key u hu
    rw [h] at ht
    exact (elimN_one d k n _ _ _ _).1 t ht

/-! ### Traces of reversed words -/

variable {Γ' : CutGraph nf}

/-- **[P4.h13.h9]** The word `w'` in reversed order has `s` times the trace of `w` against `v̸`. -/
def RevTr (H : GE.HardSplit Γ) (H' : GE.HardSplit Γ') (d : ℂ) (v : Fin 4 → ℂ) (w w' : List (Atom (Fin 4 → ℂ))) (s : ℂ) : Prop :=
  ∀ C : ℂ, (GE.flatMatD H' d [(C, w')] * γ v).trace = s * (GE.flatMatD H d [(C, w)] * γ v).trace

/-- **[P4.h13.h9]** [P4.h13.h9] from the matrices of the two words. -/
theorem revTr_of {H : GE.HardSplit Γ} {H' : GE.HardSplit Γ'} {d : ℂ} (v : Fin 4 → ℂ) {w w' : List (Atom (Fin 4 → ℂ))} {s : ℂ}
    {M N : Matrix (Fin 4) (Fin 4) ℂ} (h : ∀ C, GE.flatMatD H d [(C, w)] = C • M) (h' : ∀ C, GE.flatMatD H' d [(C, w')] = C • N)
    (hc : N = s • cjM M) : RevTr H H' d v w w' s := by
  intro C
  rw [h, h', hc]
  simp only [smul_mul_assoc, Matrix.trace_smul, trace_cjM_mul_slash, smul_eq_mul]
  ring

/-- **[P4.h13.h10]** Three slashes between four slots: photon label `m`, gluon label `n`, or both orders. -/
theorem revTr4_metric (H : GE.HardSplit Γ) (H' : GE.HardSplit Γ') (d : ℂ) (v : Fin 4 → ℂ) {m n : ℕ} (hmn : m ≠ n)
    {b1 b2 b3 b4 : Atom (Fin 4 → ℂ)}
    (hb : (b1 = .idx m ∧ b2 = .idx m ∧ b3 = .idx n ∧ b4 = .idx n) ∨ (b1 = .idx m ∧ b2 = .idx n ∧ b3 = .idx m ∧ b4 = .idx n) ∨
      (b1 = .idx m ∧ b2 = .idx n ∧ b3 = .idx n ∧ b4 = .idx m)) (x1 x2 x3 : Fin 4 → ℂ) (s1 s2 s3 : ℂ) :
    RevTr H H' d v [b4, .vec x3, b3, .vec x2, b2, .vec x1, b1]
      [b1, .vec (s1 • x1), b2, .vec (s2 • x2), b3, .vec (s3 • x3), b4] (s1 * s2 * s3) := by
  have c1 : ∀ x : Fin 4 → ℂ, sw d [x] = (2 - d) • γ x := fun x => by
    have h := sw_snoc d [] x
    rw [List.nil_append] at h
    rw [h, sw_nil, sl_nil]; simp only [mul_one, smul_mul_assoc, one_mul]; module
  rcases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · refine revTr_of v (fun C => flatMatD_two H d C n m [] [x3] [x2] [x1] [])
      (fun C => flatMatD_two H' d C m n [] [s1 • x1] [s2 • x2] [s3 • x3] []) ?_
    simp only [c1, sl_nil, sl_cons, mul_one, one_mul, map_smul, cjM_mul, cjM_slash, smul_mul_assoc, mul_smul_comm, neg_mul,
      neg_neg, smul_smul, mul_assoc]
    module
  · refine revTr_of v (M := crossMat d 0 x3 x2 x1) (N := crossMat d 0 (s1 • x1) (s2 • x2) (s3 • x3))
      (fun C => ?_) (fun C => ?_) ?_
    · rw [PartonicEval.flatMatD_crossed H d C x3 x2 x1 hmn.symm]
      simp only [crossMat, mul_assoc]; module
    · rw [PartonicEval.flatMatD_crossed H' d C _ _ _ hmn]
      simp only [crossMat, mul_assoc]; module
    · rw [cjM_crossMat_zero]
      simp only [crossMat, map_smul, smul_mul_assoc, mul_smul_comm]; module
  · refine revTr_of v (M := RegionReal.nestMat d x3 x2 x1) (N := RegionReal.nestMat d (s1 • x1) (s2 • x2) (s3 • x3))
      (fun C => ?_) (fun C => ?_) ?_
    · rw [PartonicEval.flatMatD_nested H d C x3 x2 x1 hmn, RegionReal.nestMat, smul_smul]
    · rw [PartonicEval.flatMatD_nested H' d C _ _ _ hmn, RegionReal.nestMat, smul_smul]
    · rw [cjM_nestMat]
      simp only [RegionReal.nestMat, map_smul, smul_mul_assoc, mul_smul_comm]; module

/-- **[P4.h13.h11]** A word with one pair and an odd number of slashes. -/
theorem revTr_one (H : GE.HardSplit Γ) (H' : GE.HardSplit Γ') (d : ℂ) (v : Fin 4 → ℂ) (n : ℕ) {L M R L' M' R' : List (Fin 4 → ℂ)}
    {s : ℂ} (ho : Odd (L.length + M.length + R.length)) {l m r : ℂ} (hL : sl L' = l • sl R.reverse) (hM : sl M' = m • sl M.reverse)
    (hR : sl R' = r • sl L.reverse) (hs : s = l * m * r) :
    RevTr H H' d v (av L ++ .idx n :: (av M ++ .idx n :: av R)) (av L' ++ .idx n :: (av M' ++ .idx n :: av R')) s := by
  refine revTr_of v (fun C => flatMatD_one H d C n L M R) (fun C => flatMatD_one H' d C n L' M' R') ?_
  rw [cjM_pair, ho.add_one.neg_one_pow, one_smul, hs, hL, hR, sw_eq_swLin d M', hM, map_smul, ← sw_eq_swLin]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1; ring

/-- **[P4.h13.h12]** An odd number of slashes. -/
theorem revTr_av (H : GE.HardSplit Γ) (H' : GE.HardSplit Γ') (d : ℂ) (v : Fin 4 → ℂ) {L L' : List (Fin 4 → ℂ)}
    {s : ℂ} (ho : Odd L.length) (hL : sl L' = s • sl L.reverse) : RevTr H H' d v (av L) (av L') s := by
  refine revTr_of v (fun C => flatMatD_av H d C L) (fun C => flatMatD_av H' d C L') ?_
  rw [cjM_sl, ho.add_one.neg_one_pow, one_smul, hL]

/-- **[P4.h13.h13]** Three slashes between four slots, two of them the gluon label `n`, two of them `P̸`. -/
theorem revTr4_momenta (H : GE.HardSplit Γ) (H' : GE.HardSplit Γ') (d : ℂ) (v P : Fin 4 → ℂ) (n : ℕ)
    {b1 b2 b3 b4 : Atom (Fin 4 → ℂ)}
    (hb : (b1 = .idx n ∧ b2 = .idx n ∧ b3 = .vec P ∧ b4 = .vec P) ∨
      (b1 = .idx n ∧ b2 = .vec P ∧ b3 = .idx n ∧ b4 = .vec P) ∨
      (b1 = .idx n ∧ b2 = .vec P ∧ b3 = .vec P ∧ b4 = .idx n) ∨
      (b1 = .vec P ∧ b2 = .idx n ∧ b3 = .idx n ∧ b4 = .vec P) ∨
      (b1 = .vec P ∧ b2 = .idx n ∧ b3 = .vec P ∧ b4 = .idx n) ∨
      (b1 = .vec P ∧ b2 = .vec P ∧ b3 = .idx n ∧ b4 = .idx n)) (x1 x2 x3 : Fin 4 → ℂ) (s1 s2 s3 : ℂ) :
    RevTr H H' d v [b4, .vec x3, b3, .vec x2, b2, .vec x1, b1]
      [b1, .vec (s1 • x1), b2, .vec (s2 • x2), b3, .vec (s3 • x3), b4] (s1 * s2 * s3) := by
  rcases hb with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact revTr_one H H' d v n (L := [P, x3, P, x2]) (M := [x1]) (R := [])
      (L' := []) (M' := [s1 • x1]) (R' := [s2 • x2, P, s3 • x3, P])
      (l := 1) (m := s1) (r := s2 * s3) ⟨2, rfl⟩ (by simp [sl])
      (by simp [sl]) (by simp [sl]; module) (by ring)
  · exact revTr_one H H' d v n (L := [P, x3]) (M := [x2, P, x1]) (R := [])
      (L' := []) (M' := [s1 • x1, P, s2 • x2]) (R' := [s3 • x3, P])
      (l := 1) (m := s1 * s2) (r := s3) ⟨2, rfl⟩ (by simp [sl])
      (by simp [sl]; module) (by simp [sl]) (by ring)
  · exact revTr_one H H' d v n (L := []) (M := [x3, P, x2, P, x1]) (R := [])
      (L' := []) (M' := [s1 • x1, P, s2 • x2, P, s3 • x3]) (R' := [])
      (l := 1) (m := s1 * s2 * s3) (r := 1) ⟨2, rfl⟩ (by simp [sl])
      (by simp [sl]; module) (by simp [sl]) (by ring)
  · exact revTr_one H H' d v n (L := [P, x3]) (M := [x2]) (R := [x1, P])
      (L' := [P, s1 • x1]) (M' := [s2 • x2]) (R' := [s3 • x3, P])
      (l := s1) (m := s2) (r := s3) ⟨2, rfl⟩ (by simp [sl])
      (by simp [sl]) (by simp [sl]) (by ring)
  · exact revTr_one H H' d v n (L := []) (M := [x3, P, x2]) (R := [x1, P])
      (L' := [P, s1 • x1]) (M' := [s2 • x2, P, s3 • x3]) (R' := [])
      (l := s1) (m := s2 * s3) (r := 1) ⟨2, rfl⟩ (by simp [sl])
      (by simp [sl]; module) (by simp [sl]) (by ring)
  · exact revTr_one H H' d v n (L := []) (M := [x3]) (R := [x2, P, x1, P])
      (L' := [P, s1 • x1, P, s2 • x2]) (M' := [s3 • x3]) (R' := [])
      (l := s1 * s2) (m := s3) (r := 1) ⟨2, rfl⟩ (by simp [sl]; module)
      (by simp [sl]) (by simp [sl]) (by ring)

end DISFact.HardKernelAnti
