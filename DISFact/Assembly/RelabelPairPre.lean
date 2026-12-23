import DISFact.Assembly.RelabelPreint
import DISFact.Assembly.CtHandbagRelabelPair

/-!
# [R.15a.3.p2.v61]–[R.15a.3.p2.v63] The pre-integrand of a pair-projected term transports (V6)

`preIntegrandD_unrelabel_oneGluon_pair`: `hpre` of [R.15a.3.p2.v58] on the terms with one quark pair
projection, for a graph with one gluon line on one open chain. The vertex-class region terms use
both evaluators: `T_{0} b` carries the projection on the target lines ([GE.E26d]
`preIntegrandPPT`), `T_{0,3} b` and `T_{0} T_{0,3} b` the one on chain lines ([GE.E26e]
`preIntegrandPPN`), see [R.15a.3.p3.h5q] and [R.15a.3.p3.h5zz64]. The no-gluon versions are
[R.15a.3.p2i.r1.h56] and [R.15a.3.p2i.r1.h58].
-/

namespace DISFact.GE

open Chain

variable {nf : ℕ} {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)} {σH : Equiv.Perm (Fin Γ.g.nH)}

/-- **[R.15a.3.p2.v61a]** The two end lines of the chain carry no sign. -/
theorem chainSg_inner_prod {s : ℂ} {hs : List (Fin Γ.g.nH)}
    (h : (chainSg (Γ := Γ) s hs).prod = 1) :
    (((chainSg (Γ := Γ) s hs).drop 1).dropLast).prod = 1 := by
  cases hs with
  | nil => rfl
  | cons h0 rest =>
    simp only [chainSg] at h ⊢
    cases hr : rest.reverse with
    | nil => rfl
    | cons a l =>
      rw [hr] at h
      change ((vSg s (Γ.g.vtx a) :: l.flatMap fun ho => [1, vSg s (Γ.g.vtx ho)]) ++
        [1]).dropLast.prod = 1
      rw [List.dropLast_concat]
      simpa using h

/-- **[R.15a.3.p2.v61b]** The number of chain factors [GE.E24f]. -/
theorem length_chainSg (s : ℂ) (hs : List (Fin Γ.g.nH)) :
    (chainSg (Γ := Γ) s hs).length ≤ 2 * (hs.length - 1) + 1 := by
  have key : ∀ l : List (Fin Γ.g.nH),
      (l.flatMap fun ho => [(1 : ℂ), vSg s (Γ.g.vtx ho)]).length = 2 * l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.flatMap_cons, List.length_append, ih, List.length_cons,
        List.length_nil]; ring
  cases hs with
  | nil => simp [chainSg]
  | cons h0 rest => simp only [chainSg, List.length_append, key]; simp

/-- **[R.15a.3.p2.v61c]** The target-line pre-integrand [GE.E26d] transports for a graph with one
gluon line on one open chain, whichever end of the gluon line is the representative. -/
theorem preIntegrandPPT_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    {hl hr : Fin Γ.g.nH} (hpp : t.pairProj = [.quark (σH hl) (σH hr)]) (hb : t.blobMap = none)
    (hvs : t.vsub (σV vT) = MomSub.id _) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true)
    (η : ℝ) (d : ℂ) :
    preIntegrandPPT t H η d (hs.map σH) (σV vT) =
      preIntegrandPPT t.unrelabel H.unrelabel η d hs vT := by
  have hp₀ : t.unrelabel.pairProj = [.quark hl hr] :=
    (congrArg (List.map PairProj.unrelabel) hpp).trans
      (congrArg (fun p => [p]) (PairProj.unrelabel_quark hl hr))
  obtain ⟨a', c', hp, ha', hc'⟩ := hG.legs
  have hf' : FlipTerm t.factorTerm r := ⟨hf.res, hf.lsub, hf.gnum, hf.mark⟩
  have hr₀ : ∀ h, t.unrelabel.res h = none := fun h =>
    congrArg (Option.map LineRes.unrelabel) (hf.res (σH h))
  unfold preIntegrandPPT
  rw [hpp, hp₀]
  erw [List.head?_map, List.getLast?_map]
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hG.loops, sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [colorFactorD_unrelabel_of_slots hG.slots hG.line.fix hG.colour t.unrelabel.factorTerm
      t.factorTerm rfl σ,
    targetFactor_unrelabel_term t σ H.loops hb hvs hp ha' hc']
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_)
  have hM := fun pm => pairHardMatD_unrelabel_oneGluon t.factorTerm hG.line hf' H hx η d pm hs
    hG.gluonSlot hG.verts (chainSg_inner_prod hG.sign)
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1)
  refine congrArg₂ (· * ·) ?_ ?_
  · erw [hM .metric, hM .momenta]
    rfl
  · refine pairSpinFactor_pairFlow_unrelabel_of t.unrelabel t (fun _ _ => rfl) (fun _ => rfl) hr₀
      hf.res H.loops η _ _ (fun h => ?_) hl hr
    erw [relabel_pair]
    by_cases e2 : h = Γ.g.pair h0
    · subst e2
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e2), Function.update_of_ne e2]
    by_cases e1 : h = hk
    · subst e1
      erw [Function.update_self, Function.update_self]
    erw [Function.update_of_ne (σH.injective.ne e1), Function.update_of_ne e1]
    have key : ∀ x, x = h → spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field h) (σ h).1 := by
      rintro _ rfl
      rfl
    exact key _ (σH.symm_apply_apply h)

/-- **[R.15a.3.p2.v62a]** The closed-label test [GE.E24z3] does not see a label renaming, signs or
the vectors. -/
theorem labelsPaired_ftTw {W : Type*} (U : List (FTerm W)) (c : ℂ) (e : Equiv.Perm ℕ) (χ : W → ℂ)
    (f : W → Fin 4 → ℂ) :
    labelsPaired (U.map (ftTw c e χ f)) = U.all fun x => x.2.all fun a =>
      match a with
      | .idx n => x.2.countP (fun b => match b with | .idx m => m == n | _ => false) == 2
      | _ => true := by
  unfold labelsPaired
  rw [List.all_map]
  refine congrArg (fun F => U.all F) (funext fun x => ?_)
  simp only [Function.comp_apply, ftTw, List.all_map]
  refine congrArg (fun F => x.2.all F) (funext fun a => ?_)
  cases a with
  | vec v => rfl
  | lT => rfl
  | idx n =>
    simp only [Function.comp_apply, Atom.tw, List.countP_map]
    refine congrArg (fun F => List.countP F x.2 == 2) (funext fun b => ?_)
    cases b with
    | vec v => rfl
    | lT => rfl
    | idx m => by_cases h : m = n <;> simp [Atom.tw, h, e.injective.eq_iff]

/-- **[R.15a.3.p2.v62a]** Related flat lines pass the closed-label test [GE.E24z3] together. -/
theorem FRel.labelsPaired {e : Equiv.Perm ℕ} {s : ℂ} {a a' : List (FTerm (Fin 4 → ℂ))}
    (h : FRel e s a a') : labelsPaired a' = labelsPaired a := by
  obtain ⟨U, rfl, rfl⟩ := h
  rw [labelsPaired_ftTw, labelsPaired_ftTw]

/-- **[R.15a.3.p2.v62b]** The two pieces [GE.E24z2] of a chain with factors `E` cut once at the
positions `(a, b)`. -/
noncomputable def cutPieces (E : List (List (FTerm (Fin 4 → ℂ)))) (k a b : ℕ) :
    List (List (FTerm (Fin 4 → ℂ))) :=
  [(elemSlice E (2 * (k - b) + 1) (2 * (k - a) - 1)).foldr fmul fone,
    fmul ((elemSlice E 0 (2 * (k - b))).foldr fmul fone)
      (fmul gPlusLine ((elemSlice E (2 * (k - a)) (2 * k)).foldr fmul fone))]

/-- **[R.15a.3.p2.v62c]** The three slices of [GE.E24z2] for one cut cover the list. -/
theorem elemSlice_prod (S : List ℂ) {lo hi n : ℕ} (h : lo + 1 ≤ hi) (hn : S.length ≤ n + 1) :
    (elemSlice S (lo + 1) (hi - 1)).prod *
      ((elemSlice S 0 lo).prod * (1 * (elemSlice S hi n).prod)) = S.prod := by
  have e3 : elemSlice S hi n = (S.drop (lo + 1)).drop (hi - (lo + 1)) := by
    rw [List.drop_drop, show lo + 1 + (hi - (lo + 1)) = hi by omega]
    exact List.take_of_length_le (by rw [List.length_drop]; omega)
  have e2 : elemSlice S (lo + 1) (hi - 1) = (S.drop (lo + 1)).take (hi - (lo + 1)) := by
    unfold elemSlice
    rw [show hi - 1 + 1 - (lo + 1) = hi - (lo + 1) by omega]
  have e1 : elemSlice S 0 lo = S.take (lo + 1) := rfl
  have h1 := List.prod_take_mul_prod_drop S (lo + 1)
  have h2 := List.prod_take_mul_prod_drop (S.drop (lo + 1)) (hi - (lo + 1))
  rw [e1, e2, e3, ← h1, ← h2]
  ring

/-- **[R.15a.3.p2.v62d]** Slices [GE.E24z1] of related factor lists. -/
theorem ERel.slice {e : Equiv.Perm ℕ} {S A A'} (h : ERel e S A A') (s n : ℕ) :
    ERel e (elemSlice S s n) (elemSlice A s n) (elemSlice A' s n) := (h.drop s).take _

/-- **[R.15a.3.p2.v62e]** The pieces of related chains cut once: same closed-label test and same
amplitude [GE.E24z4], if the total sign is `1`. -/
theorem cutPieces_rel {Γ Γ' : CutGraph nf} (H : HardSplit Γ) (H' : HardSplit Γ')
    (hx : H.extra = true) (hx' : H'.extra = true) (hl : H'.lsq = H.lsq) (d : ℂ)
    {e : Equiv.Perm ℕ} {S A A'} (hE : ERel e S A A') (hS : S.prod = 1) {k a b : ℕ}
    (hn : S.length ≤ 2 * k + 1) (hab : a < b) (hb : b ≤ k) :
    (cutPieces A' k a b).all labelsPaired = (cutPieces A k a b).all labelsPaired ∧
      ∀ a₀ b₀, pairNestAmpD H' d (cutPieces A' k a b) a₀ b₀ =
        pairNestAmpD H d (cutPieces A k a b) a₀ b₀ := by
  have hprod := elemSlice_prod S (lo := 2 * (k - b)) (hi := 2 * (k - a)) (by omega) hn
  rw [hS] at hprod
  have h1 := (hE.slice (2 * (k - b) + 1) (2 * (k - a) - 1)).foldr
  have h2 := (hE.slice 0 (2 * (k - b))).foldr.mul
    ((FRel.refl (e := e) gPlusLine (by simp [gPlusLine])).mul
      (hE.slice (2 * (k - a)) (2 * k)).foldr)
  refine ⟨by simp only [cutPieces, List.all_cons, List.all_nil, h1.labelsPaired,
    h2.labelsPaired], fun a₀ b₀ => ?_⟩
  have e1 := h1.flatMatD H H' hx hx' hl d (left_ne_zero_of_mul_eq_one hprod)
  have e2 := h2.flatMatD H H' hx hx' hl d (right_ne_zero_of_mul_eq_one hprod)
  revert e1 e2 hprod
  generalize (elemSlice S (2 * (k - b) + 1) (2 * (k - a) - 1)).prod = s₁
  generalize (elemSlice S 0 (2 * (k - b))).prod * (1 * (elemSlice S (2 * (k - a)) (2 * k)).prod) = s₂
  intro hprod e1 e2
  simp only [cutPieces, pairNestAmpD, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.map_nil, List.prod_nil, mul_one]
  rw [e1, e2]
  have hX : ∀ M g : Matrix (Fin 4) (Fin 4) ℂ, ∑ u : Fin 4, ∑ v : Fin 4, (s₁ • M) u v * g v u =
      s₁ * ∑ u : Fin 4, ∑ v : Fin 4, M u v * g v u := fun M g => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hs : ∀ X Y : ℂ, s₁ * X * (s₂ * Y) = X * Y := fun X Y => by
    linear_combination (X * Y) * hprod
  exact (congrArg₂ (· * ·) (hX _ _) rfl).trans (hs _ _)

/-- **[R.15a.3.p2.v62f]** The cut positions [GE.E24y3] of one quark pair projection are one pair
`(a, b)` with `a < b` on the chain. -/
theorem pairCuts_single {hs : List (Fin Γ.g.nH)} {hl hr : Fin Γ.g.nH} {cs : List (ℕ × ℕ)}
    (h : pairCuts hs [.quark hl hr] = some cs) :
    ∃ a b, cs = [(a, b)] ∧ a < b ∧ b ≤ hs.length - 1 := by
  have hat : ∀ (x y : Fin Γ.g.nH) (c : ℕ × ℕ), pairPosAt hs x y = some c →
      c.1 < c.2 ∧ c.2 ≤ hs.length - 1 := by
    intro x y c hc
    unfold pairPosAt at hc
    split_ifs at hc with hq
    obtain rfl := Option.some.inj hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at hq
    have := List.idxOf_lt_length_of_mem hq.1.2
    exact ⟨hq.2, by dsimp only; omega⟩
  have hpos : ∀ c, pairPos hs (.quark hl hr) = some c → c.1 < c.2 ∧ c.2 ≤ hs.length - 1 := by
    intro c hc
    simp only [pairPos, pairFlow] at hc
    cases hq : Γ.g.field hl <;> rw [hq] at hc <;> exact hat _ _ c hc
  cases hc : pairPos hs (.quark hl hr) with
  | none => simp [pairCuts, hc] at h
  | some c =>
    simp [pairCuts, hc, pairNested] at h
    exact ⟨c.1, c.2, h.symm, hpos c hc⟩

/-- **[R.15a.3.p2.v62g]** Guarded sums over related lists. -/
theorem guardedSum_congr {α β : Type*} {R : α → β → Prop} {l : List α} {l' : List β}
    (h : List.Forall₂ R l l') {C : α → Bool} {C' : β → Bool} {F : α → ℂ} {F' : β → ℂ}
    (hR : ∀ a b, R a b → C' b = C a ∧ F' b = F a) :
    (if l'.all C' then (l'.map F').sum else 0) = if l.all C then (l.map F).sum else 0 := by
  have key : l'.all C' = l.all C ∧ (l'.map F').sum = (l.map F).sum := by
    induction h with
    | nil => exact ⟨rfl, rfl⟩
    | cons hab _ ih =>
      simp only [List.all_cons, List.map_cons, List.sum_cons, ih.1, ih.2, (hR _ _ hab).1,
        (hR _ _ hab).2, and_self]
  rw [key.1, key.2]

/-- **[R.15a.3.p2.v62h]** The choices [GE.E24k] of one gluon line, without target gluons. -/
theorem sections_one_map {α β : Type*} (l : List α) (g : α → β) :
    ([l.map g].sections).map (fun ch => ch ++ []) = l.map fun x => [g x] := by
  simp [List.sections, Function.comp_def]

/-- **[R.15a.3.p2.v62h]** The amplitude in [GE.E26e] with one inner gluon line and no target
gluon. -/
theorem nestAmp_one {Γ : CutGraph nf} (u : Term Γ) {r : Fin Γ.g.nH}
    (hi : innerGluonReps (Γ := Γ) = [r]) (ht : tgtGluonReps (Γ := Γ) = []) (H : HardSplit Γ)
    (η : ℝ) (d : ℂ) (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (cs : List (ℕ × ℕ))
    (μT : Fin Γ.g.nH → Fin 4) (a₀ b₀ : Fin 4) :
    (let chs := (((innerGluonReps (Γ := Γ)).map fun h =>
        (gluonTermsD u H η h).map fun x => (h, x)).sections).map fun ch =>
          ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)
      if chs.all (fun ch => (pairPieceLines u H η pm hs cs ch).all labelsPaired) then
        (chs.map fun ch => (ch.map fun e => e.2.1).prod *
          pairNestAmpD H d (pairPieceLines u H η pm hs cs ch) a₀ b₀).sum
      else 0) =
    if (gluonTermsD u H η r).all
        (fun x => (pairPieceLines u H η pm hs cs [(r, x)]).all labelsPaired) then
      ((gluonTermsD u H η r).map fun x => [x.1].prod *
        pairNestAmpD H d (pairPieceLines u H η pm hs cs [(r, x)]) a₀ b₀).sum
    else 0 := by
  dsimp only
  rw [hi, ht, List.map_cons, List.map_nil, List.map_nil, sections_one_map, List.all_map,
    List.map_map]
  rfl

/-- **[R.15a.3.p2.v62i]** The amplitude in [GE.E26e] for one photon mode transports. -/
theorem nestAmp_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) (pm : PhotonMode)
    {a b : ℕ} (hab : a < b) (hb : b ≤ hs.length - 1) (μT μT' : Fin Γ.g.nH → Fin 4)
    {a₀ b₀ a₀' b₀' : Fin 4} (ha₀ : a₀' = a₀) (hb₀ : b₀' = b₀) :
    (let chs := (((innerGluonReps (Γ := Γ.relabel σV σH)).map fun h =>
        (gluonTermsD t H η h).map fun x => (h, x)).sections).map fun ch =>
          ch ++ (tgtGluonReps (Γ := Γ.relabel σV σH)).map
            (tgtGluonEntry (Γ := Γ.relabel σV σH) μT)
      if chs.all (fun ch => (pairPieceLines t H η pm (hs.map σH) [(a, b)] ch).all labelsPaired) then
        (chs.map fun ch => (ch.map fun e => e.2.1).prod *
          pairNestAmpD H d (pairPieceLines t H η pm (hs.map σH) [(a, b)] ch) a₀' b₀').sum
      else 0) =
    (let chs := (((innerGluonReps (Γ := Γ)).map fun h =>
        (gluonTermsD t.unrelabel H.unrelabel η h).map fun x => (h, x)).sections).map fun ch =>
          ch ++ (tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT')
      if chs.all (fun ch =>
          (pairPieceLines t.unrelabel H.unrelabel η pm hs [(a, b)] ch).all labelsPaired) then
        (chs.map fun ch => (ch.map fun e => e.2.1).prod *
          pairNestAmpD H.unrelabel d
            (pairPieceLines t.unrelabel H.unrelabel η pm hs [(a, b)] ch) a₀ b₀).sum
      else 0) := by
  subst ha₀ hb₀
  obtain ⟨r', hr', hi, ht⟩ := hG.line.relabel (σV := σV) (σH := σH)
  obtain ⟨e, he, he0⟩ := exists_label_perm r r'
  refine (nestAmp_one (Γ := Γ.relabel σV σH) t hi ht H η d pm _ _ μT _ _).trans (Eq.trans ?_
    (nestAmp_one t.unrelabel hG.line.inner hG.line.tgt H.unrelabel η d pm hs _ μT' _ _).symm)
  refine guardedSum_congr (gluonTermsD_oriented t hG.line hf hr' H η e) fun x z h => ?_
  obtain ⟨hc, s, hs1, hE⟩ := chainElemsD_oriented t hf.res H η pm he he0 (hG.line.fix r) hs
    hG.gluonSlot hG.verts h
  have hS : (chainSg (Γ := Γ) s hs).prod = 1 := by
    rcases hs1 with h | h <;> rw [h]
    · exact List.prod_eq_one (chainSg_one hs)
    · exact hG.sign
  have hlen : (hs.map σH).length - 1 = hs.length - 1 := by rw [List.length_map]
  obtain ⟨h1, h2⟩ := cutPieces_rel H.unrelabel H hx hx rfl d hE hS (length_chainSg s hs) hab hb
  have p1 : pairPieceLines t H η pm (hs.map σH) [(a, b)] [(r', z)] =
      cutPieces (chainElemsD (Γ := Γ.relabel σV σH) t H η pm (hs.map σH) [(r', z)])
        (hs.length - 1) a b := by
    rw [← hlen]; rfl
  have p2 : pairPieceLines t.unrelabel H.unrelabel η pm hs [(a, b)] [(r, x)] =
      cutPieces (chainElemsD t.unrelabel H.unrelabel η pm hs [(r, x)]) (hs.length - 1) a b := rfl
  rw [p1, p2]
  refine ⟨h1, ?_⟩
  rw [h2]
  exact congrArg₂ (· * ·) (congrArg (fun c : ℂ => [c].prod) hc) rfl

/-- **[R.15a.3.p2.v62]** The nested pre-integrand [GE.E26e] with one quark pair projection
transports for a graph with one gluon line on one open chain. -/
theorem preIntegrandPPN_unrelabel_oneGluon (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    {hl hr : Fin Γ.g.nH} (hpp : t.pairProj = [.quark (σH hl) (σH hr)]) (hb : t.blobMap = none)
    (hvs : t.vsub (σV vT) = MomSub.id _) (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true)
    (η : ℝ) (d : ℂ) :
    preIntegrandPPN t H η d (hs.map σH) (σV vT) =
      preIntegrandPPN t.unrelabel H.unrelabel η d hs vT := by
  have hp₀ : t.unrelabel.pairProj = [.quark hl hr] :=
    (congrArg (List.map PairProj.unrelabel) hpp).trans
      (congrArg (fun p => [p]) (PairProj.unrelabel_quark hl hr))
  obtain ⟨a', c', hp, ha', hc'⟩ := hG.legs
  have hf' : FlipTerm t.factorTerm r := ⟨hf.res, hf.lsub, hf.gnum, hf.mark⟩
  unfold preIntegrandPPN
  rw [hpp, hp₀]
  erw [pairCuts_relabel, List.head?_map, List.getLast?_map]
  cases hcs : pairCuts hs [.quark hl hr] with
  | none => rfl
  | some cs =>
  obtain ⟨a, b, rfl, hab, hbk⟩ := pairCuts_single hcs
  cases hs.head? with
  | none => rfl
  | some h0 =>
  cases hs.getLast? with
  | none => rfl
  | some hk =>
  dsimp only [Option.map]
  rw [hG.loops, sum_assign_unrelabel]
  refine congrArg₂ (· * ·) rfl (Finset.sum_congr rfl fun σ _ => ?_)
  rw [colorFactorD_unrelabel_of_slots hG.slots hG.line.fix hG.colour t.unrelabel.factorTerm
      t.factorTerm rfl σ,
    targetFactor_unrelabel_term t σ H.loops hb hvs hp ha' hc']
  refine congrArg₂ (· * ·) rfl ?_
  have key : ∀ x y : Fin Γ.g.nH, x = y →
      spin4 (Γ.g.field x) (σ x).1 = spin4 (Γ.g.field y) (σ y).1 := by
    rintro _ _ rfl
    rfl
  have ha₀ : spin4 ((Γ.relabel σV σH).g.field ((Γ.relabel σV σH).g.pair (σH hk)))
      (σ (σH.symm ((Γ.relabel σV σH).g.pair (σH hk)))).1 =
        spin4 (Γ.g.field (Γ.g.pair hk)) (σ (Γ.g.pair hk)).1 := by
    erw [relabel_pair]
    exact key _ _ (σH.symm_apply_apply _)
  have hb₀ : spin4 ((Γ.relabel σV σH).g.field (σH h0)) (σ (σH.symm (σH h0))).1 =
      spin4 (Γ.g.field h0) (σ h0).1 := key _ _ (σH.symm_apply_apply _)
  have hA := fun pm => nestAmp_unrelabel_oneGluon t.factorTerm hG hf' H hx η d pm hab hbk
    (fun h => spin4 ((Γ.relabel σV σH).g.field h) (σ (σH.symm h)).1)
    (fun h => spin4 (Γ.g.field h) (σ h).1) ha₀ hb₀
  have key2 : ∀ (c₁ c₂ A₁ A₂ B₁ B₂ : ℂ), A₁ = B₁ → A₂ = B₂ →
      -c₁ * A₁ + c₂ * A₂ = -c₁ * B₁ + c₂ * B₂ := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  exact key2 _ _ _ _ _ _ (hA .metric) (hA .momenta)

/-- **[R.15a.3.p2.v63] `hpre` on the pair-projected terms:** the pre-integrand [GE.E26] of a term of
the relabelled graph with one quark pair projection, on the target lines or on chain lines, is that
of the pulled-back term, for a graph with one gluon line on one open chain. -/
theorem preIntegrandD_unrelabel_oneGluon_pair (t : Term (Γ.relabel σV σH)) {vT : Fin Γ.g.nV}
    {r : Fin Γ.g.nH} {hs : List (Fin Γ.g.nH)} (hG : OneGluonChain Γ vT r hs) (hf : FlipTerm t r)
    (hpdf : t.kin.pdf = none) {hl hr : Fin Γ.g.nH}
    (hpp : t.pairProj = [.quark (σH hl) (σH hr)])
    (hin : (pairOnTargets hs [.quark hl hr] || (pairCuts hs [.quark hl hr]).isSome) = true)
    (hb : t.blobMap = none) (hvs : t.vsub (σV vT) = MomSub.id _)
    (H : HardSplit (Γ.relabel σV σH)) (hx : H.extra = true) (η : ℝ) (d : ℂ) :
    preIntegrandD t H η d = preIntegrandD t.unrelabel H.unrelabel η d := by
  have hp₀ : t.unrelabel.pairProj = [.quark hl hr] :=
    (congrArg (List.map PairProj.unrelabel) hpp).trans
      (congrArg (fun p => [p]) (PairProj.unrelabel_quark hl hr))
  obtain ⟨a, ha⟩ := hG.start
  have h2 : openChain { t.unrelabel with pairProj := [] } = some hs :=
    (openChain_eq_base _ rfl).trans (hG.chain _ _ hpdf)
  have h1 : openChain { t with pairProj := [] } = some (hs.map σH) :=
    (openChain_eq_base _ rfl).trans (openChain_unrelabel t.kin t.route hG.target ha
      (fun v f => (hG.slots v).2.2 (.quark f)) (hG.chain _ _ hpdf))
  have hc₀ : pairChain t.unrelabel = some hs := by
    unfold pairChain
    rw [h2, hp₀]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hin]
  have hcR : pairChain t = some (hs.map σH) := by
    unfold pairChain
    rw [h1, hpp]
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    erw [pairOnTargets_relabel, pairCuts_relabel, hin]
    rfl
  have hf1 := findTarget_relabel (σV := σV) (σH := σH) hG.target
  have hf2 : ((List.finRange Γ.g.nV).find? fun v => Γ.g.kind v == .target) = some vT :=
    find?_eq_some_of_unique (List.mem_finRange _) (by simp [(hG.target vT).2 rfl])
      (fun v _ hv => (hG.target v).1 (by simpa using hv))
  rw [preIntegrandD_of_pairProj t hpdf (by simp [hpp]),
    preIntegrandD_of_pairProj t.unrelabel hpdf (by simp [hp₀])]
  unfold preIntegrandPPD
  rw [hcR, hc₀, hf1, hf2]
  dsimp only
  rw [hpp, hp₀]
  erw [pairOnTargets_relabel]
  split_ifs
  · exact preIntegrandPPT_unrelabel_oneGluon t hG hf hpp hb hvs H hx η d
  · exact preIntegrandPPN_unrelabel_oneGluon t hG hf hpp hb hvs H hx η d

end DISFact.GE
