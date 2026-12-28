import DISFact.Assembly.HardKernelAntiNum

/-!
# Counterterm chains of the reversed graph (P4.h13.n)

The numerator [G.37.E28] of a chain with a `ctQuark` vertex, the residue term [GE.E27r] of the reversed graph, and the general
statement for order two.
-/

namespace DISFact.GE

open Complex _root_.DISFact.PartonicEval _root_.DISFact.HardKernelReal _root_.DISFact.HardKernelAnti

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[P4.h13.n1a]** A word linear in its coefficient whose reversed word has `s` times the trace. -/
def WordRev (H : HardSplit Γ) (H' : HardSplit Γ.rev) (d : ℂ) (v : Fin 4 → ℂ) (w w' : List (Chain.Atom (Fin 4 → ℂ))) (s : ℂ) : Prop :=
  ∃ M : Matrix (Fin 4) (Fin 4) ℂ, (∀ C, flatMatD H d [(C, w)] = C • M) ∧ RevTr H H' d v w w' s

/-- **[P4.h13.n1a]** A word with one contracted pair. -/
theorem wordRev_one (H : HardSplit Γ) (H' : HardSplit Γ.rev) (d : ℂ) (v : Fin 4 → ℂ) (n : ℕ) {L M R L' M' R' : List (Fin 4 → ℂ)}
    {s : ℂ} (ho : Odd (L.length + M.length + R.length)) {l m r : ℂ} (hL : sl L' = l • sl R.reverse) (hM : sl M' = m • sl M.reverse)
    (hR : sl R' = r • sl L.reverse) (hs : s = l * m * r) :
    WordRev H H' d v (av L ++ .idx n :: (av M ++ .idx n :: av R)) (av L' ++ .idx n :: (av M' ++ .idx n :: av R')) s :=
  ⟨_, fun C => flatMatD_one H d C n L M R, revTr_one H H' d v n ho hL hM hR hs⟩

/-- **[P4.h13.n1a]** A word of slashes. -/
theorem wordRev_av (H : HardSplit Γ) (H' : HardSplit Γ.rev) (d : ℂ) (v : Fin 4 → ℂ) {L L' : List (Fin 4 → ℂ)}
    {s : ℂ} (ho : Odd L.length) (hL : sl L' = s • sl L.reverse) : WordRev H H' d v (av L) (av L') s :=
  ⟨_, fun C => flatMatD_av H d C L, revTr_av H H' d v ho hL⟩

/-! ### Chains with a `ctQuark` vertex -/

section

variable (k : Kin nf) (R : MomentumRouting Γ) (H : HardSplit Γ)

/-- **[P4.h13.n1]** The facts on a chain with three vertices used below. -/
theorem chain3_facts (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) {h0 h1 h2 h3 : Fin Γ.g.nH}
    (Q : QChain Γ f h0 [h1, h2, h3])
    (hc : ∀ h ∈ [h1, h2, h3], code (Γ.g.kind (Γ.g.vtx h)) = 1 ∨ code (Γ.g.kind (Γ.g.vtx h)) = 2) :
    (∀ u g, Γ.g.kind u ≠ .qqg g) ∧
      ((lineSign Γ h1 = 1 ∧ lineSign Γ h2 = -1) ∨ (lineSign Γ h1 = -1 ∧ lineSign Γ h2 = 1)) ∧
      Γ.g.pair h0 ≠ h1 ∧ Γ.g.pair h1 ≠ h2 ∧ Γ.g.pair h2 ≠ h3 := by
  have S := revData_of hD hl Q
  have hst := vtx_step Q
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hst
  obtain ⟨e0, e1, e2⟩ := hst
  have n := Q.inner
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n
  obtain ⟨n1, n2, n3⟩ := n
  have hlast : ([h0, h1, h2, h3] : List (Fin Γ.g.nH)).getLast (by simp) = h3 := rfl
  rw [hlast] at S
  have s1 : Γ.side (Γ.g.vtx h1) = true := by rw [← e0]; exact S.sa
  have s3 : Γ.side (Γ.g.vtx h3) = false := by have := S.sb; rwa [Γ.g.pair_invol] at this
  have hne : ∀ a ∈ [h0, h1, h2, h3], ∀ b ∈ [h0, h1, h2, h3], Γ.g.pair a ≠ b := by
    intro a ha b hb e
    have h := hD.wf.dual a
    rw [e, Q.quark b hb, Q.quark a ha] at h
    cases h
  refine ⟨fun u g hg => ?_, ?_, hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp), hne _ (by simp) _ (by simp)⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Q.cover u (by rw [hg]; simp))
    have hz : code (Γ.g.kind (Γ.g.vtx x)) = 0 := by rw [hg]; rfl
    rcases hc x hx with h | h <;> rw [hz] at h <;> cases h
  · rw [lineSign_eq n1 (by rw [e1]; exact n2), lineSign_eq n2 (by rw [e2]; exact n3), e1, e2, s1, s3]
    cases Γ.side (Γ.g.vtx h2) <;> simp

/-- **[P4.h13.n2] The numerator of a chain with two currents and a `ctQuark` vertex.** -/
theorem numerator_rev_ct (hD : Γ.IsDIS) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) (hpdf : k.pdf = none) (hH : H.dir = 0)
    (η : ℝ) (d : ℂ) {h0 h1 h2 h3 : Fin Γ.g.nH} (hoc : openChain (Term.base k R) = some [h0, h1, h2, h3]) (Q : QChain Γ f h0 [h1, h2, h3])
    (hc : [code (Γ.g.kind (Γ.g.vtx h1)), code (Γ.g.kind (Γ.g.vtx h2)), code (Γ.g.kind (Γ.g.vtx h3))] ∈
      ([[2, 1, 1], [1, 2, 1], [1, 1, 2]] : List (List (Fin 4)))) :
    quarkDISNumerator (Term.base k (revRouting R)) (revSplit H) η d = quarkDISNumerator (Term.base k R) H η d := by
  have hst := vtx_step Q
  simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hst
  obtain ⟨e0, e1, e2⟩ := hst
  have n := Q.inner
  have hk := Q.kinds
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n hk
  obtain ⟨n1, n2, n3⟩ := n
  obtain ⟨k1, k2, k3⟩ := hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true] at hc
  obtain ⟨hq, hsg, p0, p1, p2⟩ := chain3_facts hD hl Q (by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> simp [a, b, c])
  have hsg' : lineSign Γ h1 * lineSign Γ h2 = -1 := by rcases hsg with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] <;> norm_num
  obtain ⟨l1, x1, L1, L1'⟩ := line_rev k R H hH η n1 (by rw [e1]; exact n2)
  obtain ⟨l2, x2, L2, L2'⟩ := line_rev k R H hH η n2 (by rw [e2]; exact n3)
  generalize lineSign Γ h1 = s1 at *
  generalize lineSign Γ h2 = s2 at *
  rcases hc with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · obtain ⟨g, j, hg⟩ := (kind_of_code k1).2.2.1 a
    obtain ⟨c1, y, V1, V1'⟩ := ctQuark_rev k R H hD hH (o := h1) (p := h0) e0 p0 (fun _ => none) (fun _ => none) hg
    obtain ⟨c2, V2, V2'⟩ := photon_rev k R H (o := h2) (p' := Γ.g.pair h1) e1 (fun _ => none) (fun _ => none) (.inl ((kind_of_code k2).2.1 b))
    obtain ⟨c3, V3, V3'⟩ := photon_rev k R H (o := h3) (p' := Γ.g.pair h2) e2 (fun _ => none) (fun _ => none) (.inl ((kind_of_code k3).2.1 c))
    refine numerator_rev3 k R H hD hl hpdf η d (fun _ => none) (fun _ => none) hoc Q hq L1 L1' L2 L2' V1 V1' V2 V2' V3 V3' (s := 1) (mul_one _) ?_ ?_
    · exact wordRev_one H (revSplit H) d _ Γ.g.nH (L := []) (M := [x2]) (R := [x1, y]) (L' := [(-1 : ℂ) • y, s1 • x1]) (M' := [s2 • x2]) (R' := [])
        (l := -s1) (m := s2) (r := 1) ⟨1, rfl⟩ (by simp [sl]) (by simp [sl]) (by simp [sl]) (by linear_combination hsg')
    · simp only [List.map_cons, List.map_nil, photonSub, ite_true, List.cons_append, List.nil_append]
      exact wordRev_av H (revSplit H) d _ (L := [cvec (momentum 1), x2, cvec (momentum 1), x1, y])
        (L' := [(-1 : ℂ) • y, s1 • x1, cvec (momentum 1), s2 • x2, cvec (momentum 1)]) ⟨2, rfl⟩ (by rcases hsg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sl])
  · obtain ⟨g, j, hg⟩ := (kind_of_code k2).2.2.1 b
    obtain ⟨c1, V1, V1'⟩ := photon_rev k R H (o := h1) (p' := Γ.g.pair h0) e0 (fun _ => none) (fun _ => none) (.inl ((kind_of_code k1).2.1 a))
    obtain ⟨c2, y, V2, V2'⟩ := ctQuark_rev k R H hD hH (o := h2) (p := h1) e1 p1 (fun _ => none) (fun _ => none) hg
    obtain ⟨c3, V3, V3'⟩ := photon_rev k R H (o := h3) (p' := Γ.g.pair h2) e2 (fun _ => none) (fun _ => none) (.inl ((kind_of_code k3).2.1 c))
    refine numerator_rev3 k R H hD hl hpdf η d (fun _ => none) (fun _ => none) hoc Q hq L1 L1' L2 L2' V1 V1' V2 V2' V3 V3' (s := 1) (mul_one _) ?_ ?_
    · exact wordRev_one H (revSplit H) d _ Γ.g.nH (L := []) (M := [x2, y, x1]) (R := []) (L' := []) (M' := [s1 • x1, (-1 : ℂ) • y, s2 • x2]) (R' := [])
        (l := 1) (m := -(s1 * s2)) (r := 1) ⟨1, rfl⟩ (by simp [sl]) (by simp [sl, smul_smul, mul_comm]) (by simp [sl]) (by linear_combination hsg')
    · simp only [List.map_cons, List.map_nil, photonSub, ite_true, List.cons_append, List.nil_append]
      exact wordRev_av H (revSplit H) d _ (L := [cvec (momentum 1), x2, y, x1, cvec (momentum 1)])
        (L' := [cvec (momentum 1), s1 • x1, (-1 : ℂ) • y, s2 • x2, cvec (momentum 1)]) ⟨2, rfl⟩ (by rcases hsg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sl])
  · obtain ⟨g, j, hg⟩ := (kind_of_code k3).2.2.1 c
    obtain ⟨c1, V1, V1'⟩ := photon_rev k R H (o := h1) (p' := Γ.g.pair h0) e0 (fun _ => none) (fun _ => none) (.inl ((kind_of_code k1).2.1 a))
    obtain ⟨c2, V2, V2'⟩ := photon_rev k R H (o := h2) (p' := Γ.g.pair h1) e1 (fun _ => none) (fun _ => none) (.inl ((kind_of_code k2).2.1 b))
    obtain ⟨c3, y, V3, V3'⟩ := ctQuark_rev k R H hD hH (o := h3) (p := h2) e2 p2 (fun _ => none) (fun _ => none) hg
    refine numerator_rev3 k R H hD hl hpdf η d (fun _ => none) (fun _ => none) hoc Q hq L1 L1' L2 L2' V1 V1' V2 V2' V3 V3' (s := 1) (mul_one _) ?_ ?_
    · exact wordRev_one H (revSplit H) d _ Γ.g.nH (L := [y, x2]) (M := [x1]) (R := []) (L' := []) (M' := [s1 • x1]) (R' := [s2 • x2, (-1 : ℂ) • y])
        (l := 1) (m := s1) (r := -s2) ⟨1, rfl⟩ (by simp [sl]) (by simp [sl]) (by simp [sl]) (by linear_combination hsg')
    · simp only [List.map_cons, List.map_nil, photonSub, ite_true, List.cons_append, List.nil_append]
      exact wordRev_av H (revSplit H) d _ (L := [y, x2, cvec (momentum 1), x1, cvec (momentum 1)])
        (L' := [cvec (momentum 1), s1 • x1, cvec (momentum 1), s2 • x2, (-1 : ℂ) • y]) ⟨2, rfl⟩ (by rcases hsg with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [sl])

/-- **[P4.h13.n3] The numerator [G.37.E28] of the reversed graph** at order two in Feynman gauge, with at most two cut lines. -/
theorem numerator_rev (hD : Γ.IsDIS) (h2 : Γ.g.gPower = 2) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f))
    (hcut : (cutReps (Γ := Γ)).length ≤ 2) (hpdf : k.pdf = none) (hG : k.gaugeParam = 1) (hH : H.dir = 0) (η : ℝ) (d : ℂ) :
    quarkDISNumerator (Term.base k (revRouting R)) (revSplit H) η d = quarkDISNumerator (Term.base k R) H η d := by
  cases hoc : openChain (Term.base k R) with
  | none =>
    have hoc' := openChain_rev_none hD.wf hD.no_pdfOp (target_unique hD) (t := Term.base k R) (t' := Term.base k (revRouting R)) rfl hpdf rfl hpdf hoc
    unfold quarkDISNumerator
    rw [hoc, hoc']
  | some hs =>
    obtain ⟨h0, l, rfl, Q⟩ := qChain_of_openChain hD (f := f) (fun h g hT hg => by
      rcases leg_cases hl hT with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hg <;> cases hg
      rfl) hoc
    have hc := Q.codes hD h2
    rcases l with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, l⟩⟩⟩⟩⟩
    · simp [orderTwoCodes] at hc
    · simp [orderTwoCodes] at hc
    · exact numerator_rev2 k R H hD hl hpdf hH η d hoc Q (by simpa [orderTwoCodes] using hc)
    · exact numerator_rev_ct k R H hD hl hpdf hH η d hoc Q (by simpa [orderTwoCodes] using hc)
    · exact numerator_rev4 k R H hD hl hcut hpdf hG hH η d hoc Q (by simpa [orderTwoCodes] using hc)
    · simp [orderTwoCodes] at hc

/-! ### The residue term -/

/-- **[P4.h13.n4]** The residue rules of the struck pair `(c, u)` [GE.E27r]. -/
def struckRes (Γ : CutGraph nf) (c u : Fin Γ.g.nH) : Fin Γ.g.nH → Option (LineRes Γ) :=
  fun h => if h = c then some .cut else if h = u then some .prop else none

/-- **[P4.h13.n4]** The residue rule of the cut line changes sign. -/
theorem resCut_rev {c u : Fin Γ.g.nH} (η : ℝ) (h1 : Γ.g.kind (Γ.g.vtx c) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target)
    (hc : Canon.isCut Γ c = true) : ∃ a : ℂ, Lead (quarkLineD ((Term.base k R).withRes (struckRes Γ c u)) H η c) a [] ∧
      Lead (quarkLineD ((Term.base k (revRouting R)).withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) (revSplit H) η (Γ.g.pair c)) (-a) [] := by
  have L := lead_resCut ((Term.base k R).withRes (struckRes Γ c u)) (fun _ => rfl) H η (ho := c) (by simp [h1, h2]) hc
    (by simp [Term.withRes, struckRes])
  have L' := lead_resCut ((Term.base k (revRouting R)).withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) (fun _ => rfl) (revSplit H) η
    (ho := Γ.g.pair c)
    (by
      change (Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair c))) == .target) = false
      rw [Γ.g.pair_invol]; simp [h1, h2])
    ((isCut_pair_eq c).trans hc) (by simp [Term.withRes, struckRes])
  have hs : Γ.side (Γ.g.vtx c) ≠ Γ.side (Γ.g.vtx (Γ.g.pair c)) := by
    simp only [Canon.isCut, Bool.and_eq_true, bne_iff_ne, ne_eq] at hc; exact hc.2
  refine ⟨_, L, ?_⟩
  have e : (if Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair c)) = true then (1 : ℂ) else -1) = -(if Γ.side (Γ.g.vtx c) = true then (1 : ℂ) else -1) := by
    change (if Γ.side (Γ.g.vtx (Γ.g.pair c)) = true then (1 : ℂ) else -1) = _
    revert hs
    cases Γ.side (Γ.g.vtx c) <;> cases Γ.side (Γ.g.vtx (Γ.g.pair c)) <;> simp
  rw [← e]; exact L'

/-- **[P4.h13.n4]** The residue rule of the on-shell line does not change. -/
theorem resProp_rev {c u : Fin Γ.g.nH} (η : ℝ) (h1 : Γ.g.kind (Γ.g.vtx u) ≠ .target) (h2 : Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target)
    (hc : Canon.isCut Γ u = false) (hcu : u ≠ c) : ∃ a : ℂ, Lead (quarkLineD ((Term.base k R).withRes (struckRes Γ c u)) H η u) a [] ∧
      Lead (quarkLineD ((Term.base k (revRouting R)).withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) (revSplit H) η (Γ.g.pair u)) a [] := by
  have hcu' : Γ.g.pair u ≠ Γ.g.pair c := fun e => hcu (by rw [← Γ.g.pair_invol u, e, Γ.g.pair_invol])
  have L := lead_resProp ((Term.base k R).withRes (struckRes Γ c u)) (fun _ => rfl) H η (ho := u) (by simp [h1, h2]) hc
    (by simp [Term.withRes, struckRes, hcu])
  have L' := lead_resProp ((Term.base k (revRouting R)).withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) (fun _ => rfl) (revSplit H) η
    (ho := Γ.g.pair u)
    (by
      change (Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair (Γ.g.pair u))) == .target) = false
      rw [Γ.g.pair_invol]; simp [h1, h2])
    ((isCut_pair_eq u).trans hc) (by
      change (if Γ.g.pair u = Γ.g.pair c then some LineRes.cut else if Γ.g.pair u = Γ.g.pair u then some LineRes.prop else none) = _
      rw [ite_eq_right hcu', ite_eq_left rfl])
  have hs : Γ.side (Γ.g.vtx (Γ.g.pair u)) = Γ.side (Γ.g.vtx u) := by
    simp only [Canon.isCut, h1, h2, Bool.and_eq_false_iff, bne_eq_false_iff_eq, false_or] at hc; exact hc.symm
  refine ⟨_, L, ?_⟩
  have e : Γ.rev.side (Γ.rev.g.vtx (Γ.g.pair u)) = Γ.side (Γ.g.vtx u) := hs
  rw [← e]; exact L'

/-- **[P4.h13.n5] The numerator of the residue term [GE.E27r].** -/
theorem numerator_rev_res (hD : Γ.IsDIS) (hg : Γ.g.gPower = 2) {f : Fin nf} (hl : partonicTreeLegs Γ (.quark f)) (hpdf : k.pdf = none)
    (hH : H.dir = 0) (η : ℝ) (d : ℂ) {c u : Fin Γ.g.nH} (hcT : Γ.g.kind (Γ.g.vtx c) ≠ .target) (hcT' : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) ≠ .target)
    (huT : Γ.g.kind (Γ.g.vtx u) ≠ .target) (huT' : Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) ≠ .target) {g g' : Fin nf} (hcq : Γ.g.field c = .quark g)
    (huq : Γ.g.field u = .quark g') (hcc : Canon.isCut Γ c = true) (huc : Canon.isCut Γ u = false)
    (hv : (Γ.g.vtx c = Γ.g.vtx (Γ.g.pair u) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx c) = .ctQuark g j) ∨
      (Γ.g.vtx u = Γ.g.vtx (Γ.g.pair c) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx u) = .ctQuark g j)) :
    quarkDISNumerator ((Term.base k (revRouting R)).withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) (revSplit H) η d =
      quarkDISNumerator ((Term.base k R).withRes (struckRes Γ c u)) H η d := by
  have hoc1 : openChain ((Term.base k R).withRes (struckRes Γ c u)) = openChain (Term.base k R) := openChain_congr_kin rfl hpdf rfl hpdf
  cases hoc : openChain (Term.base k R) with
  | none =>
    have hoc' := openChain_rev_none hD.wf hD.no_pdfOp (target_unique hD) (t := Term.base k R)
      (t' := (Term.base k (revRouting R)).withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) rfl hpdf rfl hpdf hoc
    unfold quarkDISNumerator
    rw [hoc1, hoc, hoc']
  | some hs =>
    obtain ⟨h0, l, rfl, Q⟩ := qChain_of_openChain hD (f := f) (fun h g hT hg => by
      rcases leg_cases hl hT with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1] at hg <;> cases hg
      rfl) hoc
    have hcl := Q.mem hD hcT hcq
    have hul := Q.mem hD huT huq
    have hct2 : ∃ x ∈ l, code (Γ.g.kind (Γ.g.vtx x)) = 2 := by
      rcases hv with ⟨-, a, b, e⟩ | ⟨-, a, b, e⟩
      · exact ⟨c, hcl, by rw [e]; rfl⟩
      · exact ⟨u, hul, by rw [e]; rfl⟩
    have hc := Q.codes hD hg
    have hcu : u ≠ c := fun e => by rw [e, hcc] at huc; cases huc
    rcases l with _ | ⟨h1, _ | ⟨h2, _ | ⟨h3, _ | ⟨h4, _ | ⟨h5, l⟩⟩⟩⟩⟩
    · simp [orderTwoCodes] at hc
    · simp [orderTwoCodes] at hc
    · exfalso
      obtain ⟨x, hx, h⟩ := hct2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      simp only [List.map_cons, List.map_nil, orderTwoCodes, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true,
        reduceCtorEq, and_false, false_or] at hc
      rcases hx with rfl | rfl <;> rcases hc with ⟨a, b⟩ | ⟨a, b⟩ <;> simp [h] at a b
    · have hst := vtx_step Q
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hst
      obtain ⟨e0, e1, e2⟩ := hst
      have hT3 : Γ.g.kind (Γ.g.vtx (Γ.g.pair h3)) = .target := Q.last _ rfl
      have hnd := Q.nodup
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      have n := Q.inner
      have hk := Q.kinds
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at n hk hcl hul
      obtain ⟨n1, n2, n3⟩ := n
      obtain ⟨k1, k2, k3⟩ := hk
      have hpos : ((c = h1 ∧ u = h2) ∨ (c = h2 ∧ u = h1)) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx h2) = .ctQuark g j := by
        rcases hcl with rfl | rfl | rfl
        · rcases hul with rfl | rfl | rfl
          · exact absurd rfl hcu
          · refine ⟨.inl ⟨rfl, rfl⟩, ?_⟩
            rcases hv with ⟨a, -⟩ | ⟨-, a⟩
            · exact absurd (a.trans e2) hnd.1.2
            · exact a
          · exact absurd hT3 huT'
        · rcases hul with rfl | rfl | rfl
          · refine ⟨.inr ⟨rfl, rfl⟩, ?_⟩
            rcases hv with ⟨-, a⟩ | ⟨a, -⟩
            · exact a
            · exact absurd (a.trans e2) hnd.1.2
          · exact absurd rfl hcu
          · exact absurd hT3 huT'
        · exact absurd hT3 hcT'
      obtain ⟨hpos, g2, j2, hg2⟩ := hpos
      have hb : code (Γ.g.kind (Γ.g.vtx h2)) = 2 := by rw [hg2]; rfl
      have hac : code (Γ.g.kind (Γ.g.vtx h1)) = 1 ∧ code (Γ.g.kind (Γ.g.vtx h3)) = 1 := by
        simp only [List.map_cons, List.map_nil, orderTwoCodes, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true,
          reduceCtorEq, and_false, false_or, hb] at hc
        rcases hc with ⟨-, b, -⟩ | ⟨a, -, b⟩ | ⟨-, b, -⟩
        · exact absurd b (by decide)
        · exact ⟨a, b⟩
        · exact absurd b (by decide)
      obtain ⟨hq, -, p0, p1, p2⟩ := chain3_facts hD hl Q (by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        simp [hac.1, hac.2, hb])
      obtain ⟨a, A, A'⟩ := resCut_rev k R H (u := u) η hcT hcT' hcc
      obtain ⟨b, B, B'⟩ := resProp_rev k R H (c := c) η huT huT' huc hcu
      obtain ⟨c1, V1, V1'⟩ := photon_rev k R H (o := h1) (p' := Γ.g.pair h0) e0 (struckRes Γ c u) (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))
        (.inl ((kind_of_code k1).2.1 hac.1))
      obtain ⟨c2, y, V2, V2'⟩ := ctQuark_rev k R H hD hH (o := h2) (p := h1) e1 p1 (struckRes Γ c u) (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u)) hg2
      obtain ⟨c3, V3, V3'⟩ := photon_rev k R H (o := h3) (p' := Γ.g.pair h2) e2 (struckRes Γ c u) (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))
        (.inl ((kind_of_code k3).2.1 hac.2))
      have w1 : WordRev H (revSplit H) d (cvec (momentum 1)) [.idx Γ.g.nH, .vec y, .idx Γ.g.nH] [.idx Γ.g.nH, .vec ((-1 : ℂ) • y), .idx Γ.g.nH] (-1) :=
        wordRev_one H (revSplit H) d _ Γ.g.nH (L := []) (M := [y]) (R := []) (L' := []) (M' := [(-1 : ℂ) • y]) (R' := [])
          (l := 1) (m := -1) (r := 1) ⟨0, rfl⟩ (by simp [sl]) (by simp [sl]) (by simp [sl]) (by ring)
      have w2 : WordRev H (revSplit H) d (cvec (momentum 1)) (([.idx Γ.g.nH, .vec y, .idx Γ.g.nH] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub Γ.g.nH))
          (([.idx Γ.g.nH, .vec ((-1 : ℂ) • y), .idx Γ.g.nH] : List (Chain.Atom (Fin 4 → ℂ))).map (photonSub Γ.g.nH)) (-1) := by
        simp only [List.map_cons, List.map_nil, photonSub, ite_true]
        exact wordRev_av H (revSplit H) d _ (L := [cvec (momentum 1), y, cvec (momentum 1)])
          (L' := [cvec (momentum 1), (-1 : ℂ) • y, cvec (momentum 1)]) ⟨1, rfl⟩ (by simp [sl])
      rcases hpos with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact numerator_rev3 k R H hD hl hpdf η d _ _ hoc Q hq A A' B B' V1 V1' V2 V2' V3 V3' (s := -1) (by ring) w1 w2
      · exact numerator_rev3 k R H hD hl hpdf η d _ _ hoc Q hq B B' A A' V1 V1' V2 V2' V3 V3' (s := -1) (by ring) w1 w2
    · exfalso
      obtain ⟨x, hx, h⟩ := hct2
      have hc4 : ∀ x ∈ [h1, h2, h3, h4], code (Γ.g.kind (Γ.g.vtx x)) ≠ 2 := by
        simp only [List.map_cons, List.map_nil, orderTwoCodes, List.mem_cons, List.not_mem_nil, or_false, List.cons.injEq, and_true,
          reduceCtorEq, and_false] at hc
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        rcases hc with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rw [a, b, c, d] <;> decide
      exact hc4 x hx h
    · simp [orderTwoCodes] at hc

end

/-! ### The struck lines -/

/-- **[P4.h13.n6]** The outgoing quark half-edges off the target [GE.E27q]. -/
def strOuts (Γ : CutGraph nf) : List (Fin Γ.g.nH) := (List.finRange Γ.g.nH).filter fun h =>
  isQ (Γ.g.field h) && !(Γ.g.kind (Γ.g.vtx h) == .target || Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) == .target)

/-- **[P4.h13.n6]** The uncut lines with the momentum of `c` [GE.E27q]. -/
def strSame (R : MomentumRouting Γ) (c u : Fin Γ.g.nH) : Bool :=
  !Canon.isCut Γ u && R.qCoeff u == R.qCoeff c && (List.finRange Γ.g.loops).all fun j => R.loopCoeff u j == R.loopCoeff c j

/-- **[P4.h13.n6]** The struck pairs [GE.E27q] in terms of the two lists. -/
theorem struckLines_eq (t : Term Γ) : struckLines t = if Γ.g.gPower = 2 then
    ((strOuts Γ).filter (Canon.isCut Γ)).flatMap fun c => ((strOuts Γ).filter (strSame t.route c)).map fun u => (c, u) else [] := rfl

/-- **[P4.h13.n6]** The pairing of half-edges is injective. -/
theorem pair_injective : Function.Injective Γ.g.pair := fun a b h => by rw [← Γ.g.pair_invol a, h, Γ.g.pair_invol]

/-- **[P4.h13.n6]** The half-edges in the list. -/
theorem mem_strOuts {h : Fin Γ.g.nH} : h ∈ strOuts Γ ↔ (∃ g, Γ.g.field h = .quark g) ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target ∧
    Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target := by
  simp only [strOuts, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  refine and_congr_left fun _ => ?_
  cases Γ.g.field h <;> simp [isQ]

/-- **[P4.h13.n6]** The list for the reversed graph. -/
theorem strOuts_rev (hD : Γ.IsDIS) : (strOuts Γ.rev).Perm ((strOuts Γ).map Γ.g.pair) := by
  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (((List.nodup_finRange _).filter _).map pair_injective)).2 fun h => ?_
  have e : h ∈ (strOuts Γ).map Γ.g.pair ↔ Γ.g.pair h ∈ strOuts Γ := by
    refine ⟨fun hh => ?_, fun hh => List.mem_map.2 ⟨_, hh, Γ.g.pair_invol h⟩⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hh
    rwa [Γ.g.pair_invol]
  change h ∈ strOuts Γ.rev ↔ h ∈ (strOuts Γ).map Γ.g.pair
  rw [e, mem_strOuts]
  change (∃ g, (Γ.g.field h).dual = .quark g) ∧ Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ Γ.g.kind (Γ.g.vtx (Γ.g.pair h)) ≠ .target ↔ _
  rw [mem_strOuts, Γ.g.pair_invol, hD.wf.dual]
  exact and_congr_right fun _ => and_comm

/-- **[P4.h13.n6]** The comparison of momenta on the reversed graph. -/
theorem strSame_rev (R : MomentumRouting Γ) (c u : Fin Γ.g.nH) :
    strSame (revRouting R) (Γ.g.pair c) (Γ.g.pair u) = strSame R c u := by
  have h1 : Canon.isCut Γ.rev (Γ.g.pair u) = Canon.isCut Γ u := isCut_pair_eq u
  have h2 : ((revRouting R).qCoeff (Γ.g.pair u) == (revRouting R).qCoeff (Γ.g.pair c)) = (R.qCoeff u == R.qCoeff c) := by
    change (R.qCoeff (Γ.g.pair u) == R.qCoeff (Γ.g.pair c)) = _
    rw [R.pair_q, R.pair_q, Bool.eq_iff_iff]; simp
  have h3 : ∀ j, ((revRouting R).loopCoeff (Γ.g.pair u) j == (revRouting R).loopCoeff (Γ.g.pair c) j) = (R.loopCoeff u j == R.loopCoeff c j) := by
    intro j
    change (R.loopCoeff (Γ.g.pair u) j == R.loopCoeff (Γ.g.pair c) j) = _
    rw [R.pair_loop, R.pair_loop, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    exact neg_inj
  unfold strSame
  rw [h1, h2]
  exact congrArg (_ && ·) (congrArg (fun F : Fin Γ.g.loops → Bool => (List.finRange Γ.g.loops).all F) (funext h3))

/-- **[P4.h13.n7] The struck pairs [GE.E27q]** of the reversed graph. -/
theorem struckLines_rev (hD : Γ.IsDIS) {t : Term Γ} {t' : Term Γ.rev} (hr : t'.route = revRouting t.route) :
    (struckLines t').Perm ((struckLines t).map fun p => (Γ.g.pair p.1, Γ.g.pair p.2)) := by
  rw [struckLines_eq t, struckLines_eq t', hr]
  change (if Γ.g.gPower = 2 then _ else _ : List (Fin Γ.g.nH × Fin Γ.g.nH)).Perm _
  split_ifs with hg
  · have hO := strOuts_rev hD
    have hA : ((strOuts Γ.rev).filter (Canon.isCut Γ.rev)).Perm (((strOuts Γ).filter (Canon.isCut Γ)).map Γ.g.pair) := by
      refine (hO.filter _).trans (List.Perm.of_eq ?_)
      rw [List.filter_map]
      exact congrArg _ (List.filter_congr fun x _ => isCut_pair_eq x)
    rw [List.map_flatMap]
    refine (hA.flatMap_right _).trans ?_
    rw [List.flatMap_map]
    refine List.Perm.flatMap_left _ fun c _ => ?_
    rw [List.map_map]
    refine ((hO.filter _).map _).trans (List.Perm.of_eq ?_)
    rw [List.filter_map, List.map_map]
    refine congrArg _ (List.filter_congr fun x _ => ?_)
    exact strSame_rev t.route c x
  · exact List.Perm.refl _

/-- **[P4.h13.n8]** The condition of [GE.E27r]. -/
def strCond (Γ : CutGraph nf) (c u : Fin Γ.g.nH) : Prop :=
  (Γ.g.vtx c = Γ.g.vtx (Γ.g.pair u) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx c) = .ctQuark g j) ∨
    (Γ.g.vtx u = Γ.g.vtx (Γ.g.pair c) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx u) = .ctQuark g j)

/-- **[P4.h13.n8]** The condition on the reversed graph. -/
theorem strCond_rev (c u : Fin Γ.g.nH) : strCond Γ.rev (Γ.g.pair c) (Γ.g.pair u) ↔ strCond Γ c u := by
  change ((Γ.g.vtx (Γ.g.pair c) = Γ.g.vtx (Γ.g.pair (Γ.g.pair u)) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) = .ctQuark g j) ∨
    (Γ.g.vtx (Γ.g.pair u) = Γ.g.vtx (Γ.g.pair (Γ.g.pair c)) ∧ ∃ g j, Γ.g.kind (Γ.g.vtx (Γ.g.pair u)) = .ctQuark g j)) ↔ _
  rw [Γ.g.pair_invol, Γ.g.pair_invol, or_comm]
  refine or_congr ⟨fun h => ⟨h.1.symm, by rw [← h.1]; exact h.2⟩, fun h => ⟨h.1.symm, by rw [← h.1]; exact h.2⟩⟩
    ⟨fun h => ⟨h.1.symm, by rw [← h.1]; exact h.2⟩, fun h => ⟨h.1.symm, by rw [← h.1]; exact h.2⟩⟩

/-- **[P4.h13.n8]** The residue term [GE.E27r] for one struck pair. -/
open Classical in
theorem struckCt_single {t : Term Γ} {c u : Fin Γ.g.nH} (h : struckLines t = [(c, u)]) :
    struckCt t = if strCond Γ c u then some (t.withRes (struckRes Γ c u)) else none := by
  have key : ∀ v : Fin Γ.g.nV, (match Γ.g.kind v with | .ctQuark _ _ => true | _ => false) = true ↔ ∃ g j, Γ.g.kind v = .ctQuark g j := by
    intro v; cases Γ.g.kind v <;> simp
  unfold struckCt
  rw [h]
  dsimp only
  refine ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  exact or_congr (and_congr_right fun _ => key _) (and_congr_right fun _ => key _)

/-- **[P4.h13.n8]** There is no residue term without a single struck pair. -/
theorem struckCt_none {t : Term Γ} (h : ∀ p, struckLines t ≠ [p]) : struckCt t = none := by
  unfold struckCt
  split
  · exact absurd ‹_› (h _)
  · rfl

/-- **[P4.h13.n9] The residue term [GE.E27r] of the reversed graph**: absent on both graphs, or with the reversed struck pair. -/
theorem struckCt_rev (hD : Γ.IsDIS) {t : Term Γ} {t' : Term Γ.rev} (hr : t'.route = revRouting t.route) :
    (struckCt t = none ∧ struckCt t' = none) ∨ ∃ c u, struckLines t = [(c, u)] ∧ strCond Γ c u ∧
      struckCt t = some (t.withRes (struckRes Γ c u)) ∧
      struckCt t' = some (t'.withRes (struckRes Γ.rev (Γ.g.pair c) (Γ.g.pair u))) := by
  have hP := struckLines_rev hD hr
  by_cases h : ∃ p, struckLines t = [p]
  · obtain ⟨⟨c, u⟩, h⟩ := h
    rw [h] at hP
    have h' := List.perm_singleton.1 hP
    by_cases hc : strCond Γ c u
    · exact .inr ⟨c, u, h, hc, by rw [struckCt_single h, ite_eq_left hc],
        by rw [struckCt_single h', ite_eq_left ((strCond_rev c u).2 hc)]⟩
    · exact .inl ⟨by rw [struckCt_single h, ite_eq_right hc], by rw [struckCt_single h', ite_eq_right fun x => hc ((strCond_rev c u).1 x)]⟩
  · refine .inl ⟨struckCt_none fun p hp => h ⟨p, hp⟩, struckCt_none fun p hp => ?_⟩
    have hlen := hP.length_eq
    rw [hp, List.length_map] at hlen
    exact h (List.length_eq_one_iff.1 hlen.symm)

/-- **[P4.h13.n9]** The two lines of a struck pair. -/
theorem mem_struckLines {t : Term Γ} {c u : Fin Γ.g.nH} (h : (c, u) ∈ struckLines t) :
    c ∈ strOuts Γ ∧ Canon.isCut Γ c = true ∧ u ∈ strOuts Γ ∧ Canon.isCut Γ u = false := by
  rw [struckLines_eq] at h
  split_ifs at h with hg
  · obtain ⟨x, hx, h⟩ := List.mem_flatMap.1 h
    obtain ⟨y, hy, h⟩ := List.mem_map.1 h
    cases h
    obtain ⟨a, b⟩ := List.mem_filter.1 hx
    obtain ⟨c, d⟩ := List.mem_filter.1 hy
    simp only [strSame, Bool.and_eq_true, Bool.not_eq_true'] at d
    exact ⟨a, b, c, d.1.1⟩
  · cases h

end DISFact.GE
