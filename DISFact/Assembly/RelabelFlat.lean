import DISFact.Assembly.RelabelTermEval

/-!
# [R.15a.3.p2.v59a]–[R.15a.3.p2.v59h] The Dirac pipeline under label renaming and vector signs (V6)

A relabelling can flip the representative `h < pair h` of an inner gluon line. The gluon terms
[GE.E23a] are then read at the other end: the Lorentz label of the line is renamed, and the slashed
momentum `k̸` becomes `-(-k)̸`, the same matrix but another flat term. The pipeline [N.E2] picks
fresh labels from the labels present, so it is not natural in the labels; its value is.

`ftTw c e χ f` sends a flat term over symbolic vectors `W` to one over `V`: vectors by `f` with a
factor `χ`, labels by the permutation `e`, an overall factor `c`. [R.15a.3.p2.v59f]: the value of
[N.E2] on such an image depends on `χ w • f w` only, up to the factor `c`.
-/

namespace DISFact.Chain

variable {V W : Type*}

/-- **[R.15a.3.p2.v59a]** An atom with its vector mapped by `f` and its label by `e`. -/
def Atom.tw (e : Equiv.Perm ℕ) (f : W → V) : Atom W → Atom V
  | .vec v => .vec (f v)
  | .idx k => .idx (e k)
  | .lT => .lT

/-- **[R.15a.3.p2.v59a]** The factor `χ` of an atom (`1` unless it is a vector). -/
def Atom.sg (χ : W → ℂ) : Atom W → ℂ
  | .vec v => χ v
  | _ => 1

/-- **[R.15a.3.p2.v59a]** The factor of a word. -/
def wsg (χ : W → ℂ) (w : List (Atom W)) : ℂ := (w.map (Atom.sg χ)).prod

/-- **[R.15a.3.p2.v59a]** The image of a flat term. -/
def ftTw (c : ℂ) (e : Equiv.Perm ℕ) (χ : W → ℂ) (f : W → V) (t : FTerm W) : FTerm V :=
  (c * wsg χ t.2 * t.1, t.2.map (Atom.tw e f))

section Words

variable (e : Equiv.Perm ℕ) (χ : W → ℂ) (f : W → V)

/-- **[R.15a.3.p2.v59b]** The factor of a concatenation. -/
@[simp] theorem wsg_append (a b : List (Atom W)) : wsg χ (a ++ b) = wsg χ a * wsg χ b := by
  simp [wsg]

/-- **[R.15a.3.p2.v59b]** The factor of `a :: w`. -/
@[simp] theorem wsg_cons (a : Atom W) (w : List (Atom W)) :
    wsg χ (a :: w) = a.sg χ * wsg χ w := by
  simp [wsg]

/-- **[R.15a.3.p2.v59b]** The factor of the empty word. -/
@[simp] theorem wsg_nil : wsg χ ([] : List (Atom W)) = 1 := rfl

/-- **[R.15a.3.p2.v59b]** The factor of a reversed word. -/
@[simp] theorem wsg_reverse (w : List (Atom W)) : wsg χ w.reverse = wsg χ w := by
  rw [wsg, List.map_reverse, List.prod_reverse, wsg]

/-- **[R.15a.3.p2.v59b]** The labels of a mapped word. -/
theorem filterMap_label?_tw (w : List (Atom W)) :
    (w.map (Atom.tw e f)).filterMap Atom.label? = (w.filterMap Atom.label?).map e := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [Atom.tw, Atom.label?, List.filterMap_cons, ih]

/-- **[R.15a.3.p2.v59b]** `innermost` commutes with a permutation of the labels. -/
theorem innermost_map : ∀ ks : List ℕ, innermost (ks.map e) = (innermost ks).map e
  | [] => rfl
  | [_] => rfl
  | a :: b :: r => by
    have ih := innermost_map (b :: r)
    simp only [List.map_cons] at ih
    simp only [List.map_cons, innermost, e.injective.eq_iff, ih]
    split_ifs <;> rfl

/-- **[R.15a.3.p2.v59b]** `pickLabel` commutes with a permutation of the labels. -/
theorem pickLabel_tw (w : List (Atom W)) :
    pickLabel (w.map (Atom.tw e f)) = (pickLabel w).map e := by
  simp only [pickLabel, filterMap_label?_tw, innermost_map]
  rcases innermost (w.filterMap Atom.label?) with _ | a
  · simp
  · rfl

/-- **[R.15a.3.p2.v59b]** The number of `l̸_T` is unchanged. -/
theorem ltCount_tw (w : List (Atom W)) : ltCount (w.map (Atom.tw e f)) = ltCount w := by
  simp only [ltCount, List.countP_map]
  congr 1
  funext a
  cases a <;> rfl

/-- **[R.15a.3.p2.v59b]** Label-freeness is unchanged. -/
theorem labelFree_tw (w : List (Atom W)) : labelFree (w.map (Atom.tw e f)) = labelFree w := by
  simp only [labelFree, List.all_map]
  congr 1
  funext a
  cases a <;> rfl

/-- **[R.15a.3.p2.v59b]** `splitLT` transports. -/
theorem splitLT_tw (w : List (Atom W)) : splitLT (w.map (Atom.tw e f)) =
    (splitLT w).map fun ps => (ps.1.map (Atom.tw e f), ps.2.map (Atom.tw e f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : (a.tw e f).isLT = a.isLT := by cases a <;> rfl
    simp only [List.map_cons, splitLT, ha, ih]
    split <;> simp [Option.map_map, Function.comp_def]

/-- **[R.15a.3.p2.v59b]** `splitLT2` transports. -/
theorem splitLT2_tw (w : List (Atom W)) : splitLT2 (w.map (Atom.tw e f)) =
    (splitLT2 w).map fun x =>
      (x.1.map (Atom.tw e f), x.2.1.map (Atom.tw e f), x.2.2.map (Atom.tw e f)) := by
  unfold splitLT2
  rw [splitLT_tw]
  rcases splitLT w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some]
    rw [splitLT_tw]
    rcases splitLT s with _ | ⟨M, R⟩ <;> rfl

/-- **[R.15a.3.p2.v59b]** `splitAux` transports. -/
theorem splitAux_tw (k : ℕ) (w : List (Atom W)) : splitAux (e k) (w.map (Atom.tw e f)) =
    (splitAux k w).map fun ps => (ps.1.map (Atom.tw e f), ps.2.map (Atom.tw e f)) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : (a.tw e f).hasLabel (e k) = a.hasLabel k := by
      cases a <;> simp [Atom.tw, Atom.hasLabel]
    simp only [List.map_cons, splitAux, ha, ih]
    split <;> simp [Option.map_map, Function.comp_def]

/-- **[R.15a.3.p2.v59b]** `splitPair` transports. -/
theorem splitPair_tw (k : ℕ) (w : List (Atom W)) : splitPair (e k) (w.map (Atom.tw e f)) =
    (splitPair k w).map fun x =>
      (x.1.map (Atom.tw e f), x.2.1.map (Atom.tw e f), x.2.2.map (Atom.tw e f)) := by
  unfold splitPair
  rw [splitAux_tw]
  rcases splitAux k w with _ | ⟨L, s⟩
  · rfl
  · simp only [Option.map_some]
    rw [splitAux_tw]
    rcases splitAux k s with _ | ⟨M, R⟩ <;> rfl

/-- **[R.15a.3.p2.v59c]** The pair reduction transports. -/
theorem cpairRev_tw (d : ℂ) (R : List (Atom W)) : cpairRev d (R.map (Atom.tw e f)) =
    (cpairRev d R).map fun t => (t.1, t.2.map (Atom.tw e f)) := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    simp only [List.map_cons, cpairRev, ih, List.map_map, List.map_reverse,
      Function.comp_def, List.map_append, List.map_nil]

/-- **[R.15a.3.p2.v59c]** The terms of the pair reduction have the factor of the interior. -/
theorem wsg_cpairRev (d : ℂ) (R : List (Atom W)) :
    ∀ t ∈ cpairRev d R, wsg χ t.2 = wsg χ R := by
  induction R with
  | nil => intro t ht; simp only [cpairRev, List.mem_singleton] at ht; subst ht; rfl
  | cons x R ih =>
    intro t ht
    simp only [cpairRev, List.mem_cons, List.mem_map] at ht
    rcases ht with rfl | ⟨s, hs, rfl⟩
    · simp
    · simp [ih s hs, mul_comm]

/-- **[R.15a.3.p2.v59c]** Elimination of one label transports. -/
theorem elimTerm_tw (c d : ℂ) (k : ℕ) (t : FTerm W) :
    elimTerm d (e k) (ftTw c e χ f t) = (elimTerm d k t).map (ftTw c e χ f) := by
  unfold elimTerm
  rw [show (ftTw c e χ f t).2 = t.2.map (Atom.tw e f) from rfl, splitPair_tw]
  rcases h : splitPair k t.2 with _ | ⟨L, M, R⟩
  · rfl
  · simp only [Option.map_some, cpair, ← List.map_reverse, cpairRev_tw, List.map_map]
    refine List.map_congr_left fun s hs => ?_
    have h1 := wsg_cpairRev χ d _ s hs
    rw [wsg_reverse] at h1
    refine Prod.ext ?_ (by simp [ftTw])
    simp only [Function.comp_apply, ftTw, splitPair_spec' k h, wsg_append, wsg_cons, h1, Atom.sg]
    ring

/-- **[R.15a.3.p2.v59c]** Elimination of all labels transports. -/
theorem elimN_tw (c d : ℂ) : ∀ (n : ℕ) (t : FTerm W),
    elimN d n (ftTw c e χ f t) = (elimN d n t).map (ftTw c e χ f)
  | 0, _ => rfl
  | n + 1, t => by
    simp only [elimN, show (ftTw c e χ f t).2 = t.2.map (Atom.tw e f) from rfl, pickLabel_tw]
    rcases pickLabel t.2 with _ | k
    · rfl
    · simp only [Option.map_some, elimTerm_tw, List.flatMap_map, List.map_flatMap, elimN_tw c d n]

end Words

section Rel

variable (c : ℂ) (χ : W → ℂ) (f : W → V)

/-- **[R.15a.3.p2.v59d]** `t'` is the image of `t` for some permutation of the labels. -/
def TwRel (t' : FTerm V) (t : FTerm W) : Prop := ∃ e, t' = ftTw c e χ f t

/-- **[R.15a.3.p2.v59d]** Labels of a word are below its fresh label. -/
theorem lt_freshLabel {w : List (Atom V)} {k : ℕ} (hk : Atom.idx k ∈ w) : k < freshLabel w := by
  have h : k ∈ w.filterMap Atom.label? := List.mem_filterMap.2 ⟨_, hk, rfl⟩
  have key : ∀ l : List ℕ, k ∈ l → k ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      rcases List.mem_cons.1 h with rfl | h
      · exact le_max_left _ _
      · exact (ih h).trans (le_max_right _ _)
  exact Nat.lt_succ_of_le (key _ h)

/-- **[R.15a.3.p2.v59d]** A permutation of the labels that agrees with `e` on `w` and maps the
fresh label of `w` to that of its image. -/
theorem exists_perm_fresh (e : Equiv.Perm ℕ) (w : List (Atom W)) :
    ∃ e' : Equiv.Perm ℕ, e' (freshLabel w) = freshLabel (w.map (Atom.tw e f)) ∧
      ∀ a ∈ w, a.tw e' f = a.tw e f := by
  set b := freshLabel (w.map (Atom.tw e f)) with hb
  refine ⟨(Equiv.swap (freshLabel w) (e.symm b)).trans e, by simp, fun a ha => ?_⟩
  cases a with
  | vec v => rfl
  | lT => rfl
  | idx k =>
    have h1 : k ≠ freshLabel w := (lt_freshLabel ha).ne
    have h2 : k ≠ e.symm b := by
      rintro rfl
      have := lt_freshLabel (List.mem_map_of_mem (f := Atom.tw e f) ha)
      simp only [Equiv.apply_symm_apply] at this
      exact this.ne hb
    simp only [Atom.tw, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]

variable {c χ f}

/-- **[R.15a.3.p2.v59d]** The extra-dimension CDR [N.E1] of related terms. -/
theorem cdrTermEps_tw {n nb e₁ e₂ : W} (hn : χ n = 1) (hnb : χ nb = 1) (h1 : χ e₁ = 1)
    (h2 : χ e₂ = 1) (d : ℂ) (e : Equiv.Perm ℕ) (t : FTerm W) :
    Option.Rel (fun p' p => List.Forall₂ (TwRel c χ f) p'.1 p.1 ∧
        List.Forall₂ (TwRel c χ f) p'.2 p.2)
      (cdrTermEps (f n) (f nb) (f e₁) (f e₂) d (ftTw c e χ f t)) (cdrTermEps n nb e₁ e₂ d t) := by
  unfold cdrTermEps
  simp only [show (ftTw c e χ f t).2 = t.2.map (Atom.tw e f) from rfl, ltCount_tw]
  split_ifs
  · exact .some ⟨.cons ⟨e, rfl⟩ .nil, .nil⟩
  · exact .some ⟨.nil, .nil⟩
  · rw [splitLT2_tw]
    obtain ⟨e', he, hw⟩ := exists_perm_fresh f e t.2
    rcases h : splitLT2 t.2 with _ | ⟨L, M, R⟩
    · exact .none
    · have hs := splitLT2_spec h
      have hL : L.map (Atom.tw e f) = L.map (Atom.tw e' f) :=
        List.map_congr_left fun a ha => (hw a (by rw [hs]; simp [ha])).symm
      have hM : M.map (Atom.tw e f) = M.map (Atom.tw e' f) :=
        List.map_congr_left fun a ha => (hw a (by rw [hs]; simp [ha])).symm
      have hR : R.map (Atom.tw e f) = R.map (Atom.tw e' f) :=
        List.map_congr_left fun a ha => (hw a (by rw [hs]; simp [ha])).symm
      have hg : wsg χ t.2 = wsg χ L * (wsg χ M * wsg χ R) := by
        rw [hs]; simp [Atom.sg]
      simp only [Option.map_some, ← he]
      refine .some ⟨.nil, .cons ⟨e', ?_⟩ (.cons ⟨e', ?_⟩ (.cons ⟨e', ?_⟩
        (.cons ⟨e', ?_⟩ (.cons ⟨e', ?_⟩ .nil))))⟩ <;>
      · refine Prod.ext ?_ (by simp [ftTw, Atom.tw, hL, hM, hR])
        simp only [ftTw, hg, wsg_append, wsg_cons, Atom.sg, hn, hnb, h1, h2]
        ring
  · exact .none

/-- **[R.15a.3.p2.v59e]** Related lists have related eliminations. -/
theorem elim_flatMap_tw (d : ℂ) {ts' : List (FTerm V)} {ts : List (FTerm W)}
    (h : List.Forall₂ (TwRel c χ f) ts' ts) :
    List.Forall₂ (TwRel c χ f) (ts'.flatMap fun t => elimN d t.2.length t)
      (ts.flatMap fun t => elimN d t.2.length t) := by
  induction h with
  | nil => exact .nil
  | @cons t' t ts' ts ht _ ih =>
    obtain ⟨e, rfl⟩ := ht
    simp only [List.flatMap_cons]
    refine List.rel_append ?_ ih
    rw [show (ftTw c e χ f t).2.length = t.2.length from List.length_map _, elimN_tw,
      List.forall₂_map_left_iff]
    exact List.forall₂_same.2 fun s _ => ⟨e, rfl⟩

/-- **[R.15a.3.p2.v59e]** Related lists are label-free together. -/
theorem all_labelFree_tw {ts' : List (FTerm V)} {ts : List (FTerm W)}
    (h : List.Forall₂ (TwRel c χ f) ts' ts) :
    ts'.all (fun t => labelFree t.2) = ts.all fun t => labelFree t.2 := by
  induction h with
  | nil => rfl
  | cons ht _ ih =>
    obtain ⟨e, rfl⟩ := ht
    simp only [List.all_cons, ih, show ∀ t, (ftTw c e χ f t).2 = t.2.map (Atom.tw e f) from
      fun _ => rfl, labelFree_tw]

/-- **[R.15a.3.p2.v59e]** The CDR step on related lists. -/
theorem mapM_cdr_tw {n nb e₁ e₂ : W} (hn : χ n = 1) (hnb : χ nb = 1) (h1 : χ e₁ = 1)
    (h2 : χ e₂ = 1) (d : ℂ) (e : Equiv.Perm ℕ) (ts : List (FTerm W)) :
    Option.Rel (fun P' P => List.Forall₂ (TwRel c χ f) (P'.map Prod.fst).flatten
          (P.map Prod.fst).flatten ∧
        List.Forall₂ (TwRel c χ f) (P'.map Prod.snd).flatten (P.map Prod.snd).flatten)
      ((ts.map (ftTw c e χ f)).mapM (cdrTermEps (f n) (f nb) (f e₁) (f e₂) d))
      (ts.mapM (cdrTermEps n nb e₁ e₂ d)) := by
  induction ts with
  | nil => exact .some ⟨.nil, .nil⟩
  | cons t ts ih =>
    have ht := cdrTermEps_tw (c := c) (f := f) hn hnb h1 h2 d e t
    simp only [List.map_cons, List.mapM_cons]
    generalize cdrTermEps (f n) (f nb) (f e₁) (f e₂) d (ftTw c e χ f t) = a at ht ⊢
    generalize cdrTermEps n nb e₁ e₂ d t = b at ht ⊢
    generalize (ts.map (ftTw c e χ f)).mapM (cdrTermEps (f n) (f nb) (f e₁) (f e₂) d) = a' at ih ⊢
    generalize ts.mapM (cdrTermEps n nb e₁ e₂ d) = b' at ih ⊢
    cases ht with
    | none => exact .none
    | some hp =>
      cases ih with
      | none => exact .none
      | some hq => exact .some ⟨List.rel_append hp.1 hq.1, List.rel_append hp.2 hq.2⟩

/-- **[R.15a.3.p2.v59f]** The value of label-free related lists. -/
theorem eval_tw {χ : W → ℂ} {f g : W → Fin 4 → ℂ} (hg : ∀ w, χ w • f w = g w) (d : ℂ)
    {ts' : List (FTerm (Fin 4 → ℂ))} {ts : List (FTerm W)}
    (h : List.Forall₂ (TwRel c χ f) ts' ts) (hl : ts.all (fun t => labelFree t.2) = true) :
    (toWord ts').eval (DiracModelD.rules d) =
      c • (toWord (ts.map (ftMap g))).eval (DiracModelD.rules d) := by
  have hl' := (all_labelFree_tw h).trans hl
  have hlg : ∀ t ∈ ts.map (ftMap g), labelFree t.2 = true := by
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
    rw [ftMap_snd, labelFree_map]
    exact List.all_eq_true.1 hl u hu
  rw [eval_toWord _ (fun _ => 0) 0 _ (List.all_eq_true.1 hl'), eval_toWord _ (fun _ => 0) 0 _ hlg]
  clear hlg hl'
  induction h with
  | nil => simp [fsum]
  | @cons t' t ts' ts ht _ ih =>
    obtain ⟨e, rfl⟩ := ht
    simp only [List.all_cons, Bool.and_eq_true] at hl
    rw [List.map_cons, fsum_cons, fsum_cons, ih hl.2, smul_add]
    congr 1
    have hw : ∀ w : List (Atom W), labelFree w = true →
        wsg χ w • wordEnv (DiracModelD.rules d) (fun _ => 0) 0 (w.map (Atom.tw e f)) =
          wordEnv (DiracModelD.rules d) (fun _ => 0) 0 (w.map (Atom.map g)) := by
      intro w
      induction w with
      | nil => intro _; simp [wordEnv]
      | cons a w iw =>
        intro hw
        simp only [labelFree, List.all_cons, Bool.and_eq_true] at hw
        have := iw hw.2
        cases a with
        | idx k => simp at hw
        | lT => simp at hw
        | vec v =>
          simp only [wordEnv, List.map_cons, List.prod_cons, wsg_cons, Atom.tw, Atom.map, Atom.sg,
            Atom.vecOf, ← hg v, map_smul] at this ⊢
          rw [← this, smul_mul_assoc, mul_smul_comm, smul_smul]
    simp only [ftTw, ftMap, ← hw t.2 hl.1, smul_smul]
    congr 1
    ring

end Rel

end DISFact.Chain

namespace DISFact.GE

open Chain

variable {nf : ℕ}

/-- **[R.15a.3.p2.v59g]** Value of the pipeline [N.E2] on symbolic vectors with values `g`. -/
noncomputable def flatVal {W : Type*} (g : W → Fin 4 → ℂ) (n nb e₁ e₂ : W) (lsq : ℝ) (d : ℂ)
    (U : List (FTerm W)) : Matrix (Fin 4) (Fin 4) ℂ :=
  match uncrossSplitEps n nb e₁ e₂ d (U.filter fun t => decide (t.1 ≠ 0)) with
  | some (w₀, w₁) => (toWord (w₀.map (ftMap g))).eval (DiracModelD.rules d) +
      (lsq : ℂ) • (toWord (w₁.map (ftMap g))).eval (DiracModelD.rules d)
  | none => 0

/-- **[R.15a.3.p2.v59g] The flat matrix [GE.E24g] of an image** in the scheme `r = 2`: it depends
on the labels, the signs and the vectors only through `χ w • f w`. -/
theorem flatMatD_tw {Γ : CutGraph nf} {W : Type*} (H : HardSplit Γ) (hx : H.extra = true) (d : ℂ)
    {c : ℂ} (hc : c ≠ 0) (e : Equiv.Perm ℕ) {χ : W → ℂ} {f g : W → Fin 4 → ℂ}
    (hχ : ∀ w, χ w ≠ 0) (hg : ∀ w, χ w • f w = g w) {n nb e₁ e₂ : W}
    (hn : χ n = 1 ∧ f n = FourD.nP) (hnb : χ nb = 1 ∧ f nb = FourD.nM)
    (h1 : χ e₁ = 1 ∧ f e₁ = FourD.e1) (h2 : χ e₂ = 1 ∧ f e₂ = FourD.e2) (U : List (FTerm W)) :
    flatMatD H d (U.map (ftTw c e χ f)) = c • flatVal g n nb e₁ e₂ H.lsq d U := by
  have hw : ∀ w : List (Atom W), wsg χ w ≠ 0 := by
    intro w
    induction w with
    | nil => simp
    | cons a w ih =>
      rw [wsg_cons]
      refine mul_ne_zero ?_ ih
      cases a <;> simp [Atom.sg, hχ]
  have hf : (U.map (ftTw c e χ f)).filter (fun t => decide (t.1 ≠ 0)) =
      (U.filter fun t => decide (t.1 ≠ 0)).map (ftTw c e χ f) := by
    rw [List.filter_map]
    refine congrArg (fun p : FTerm W → Bool => (U.filter p).map (ftTw c e χ f)) (funext fun t => ?_)
    simp [ftTw, hc, hw t.2]
  unfold flatMatD flatVal
  simp only [hf, hx, ite_true]
  generalize U.filter (fun t => decide (t.1 ≠ 0)) = U'
  have hm := mapM_cdr_tw (c := c) (f := f) hn.1 hnb.1 h1.1 h2.1 d e U'
  rw [hn.2, hnb.2, h1.2, h2.2] at hm
  unfold uncrossSplitEps
  generalize (U'.map (ftTw c e χ f)).mapM
    (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d) = a at hm ⊢
  generalize U'.mapM (cdrTermEps n nb e₁ e₂ d) = b at hm ⊢
  cases hm with
  | none => simp
  | @some P' P hp =>
    have r0 := elim_flatMap_tw d hp.1
    have r1 := elim_flatMap_tw d hp.2
    have ha := all_labelFree_tw (List.rel_append r0 r1)
    dsimp only
    rw [ha]
    split_ifs with hl
    · rw [List.all_append, Bool.and_eq_true] at hl
      dsimp only
      rw [eval_tw hg d r0 hl.1, eval_tw hg d r1 hl.2, smul_add, smul_comm c]
    · simp

/-- **[R.15a.3.p2.v59h]** Real vectors as symbolic vectors with a sign mark. -/
abbrev SVec := (Fin 4 → ℂ) × Bool

/-- **[R.15a.3.p2.v59h]** The sign of a marked vector. -/
def sSgn (w : SVec) : ℂ := if w.2 then -1 else 1

/-- **[R.15a.3.p2.v59h]** The marked vector with its sign moved into the vector. -/
def sVec (w : SVec) : Fin 4 → ℂ := if w.2 then -w.1 else w.1

/-- **[R.15a.3.p2.v59h]** Two flat lines that differ by the renaming `e` of the labels, by moving
signs between coefficients and vectors, and by the factor `s`. -/
def FRel (e : Equiv.Perm ℕ) (s : ℂ) (ts ts' : List (FTerm (Fin 4 → ℂ))) : Prop :=
  ∃ U : List (FTerm SVec), ts = U.map (ftTw 1 1 (fun _ => 1) Prod.fst) ∧
    ts' = U.map (ftTw s e sSgn sVec)

/-- **[R.15a.3.p2.v59h] Related flat lines have proportional flat matrices** (`r = 2`). -/
theorem FRel.flatMatD {Γ Γ' : CutGraph nf} (H : HardSplit Γ) (H' : HardSplit Γ')
    (hx : H.extra = true) (hx' : H'.extra = true) (hl : H'.lsq = H.lsq) (d : ℂ)
    {e : Equiv.Perm ℕ} {s : ℂ} (hs : s ≠ 0) {ts ts' : List (FTerm (Fin 4 → ℂ))}
    (h : FRel e s ts ts') : GE.flatMatD H' d ts' = s • GE.flatMatD H d ts := by
  obtain ⟨U, rfl, rfl⟩ := h
  rw [flatMatD_tw (g := Prod.fst) (n := (FourD.nP, false)) (nb := (FourD.nM, false))
      (e₁ := (FourD.e1, false)) (e₂ := (FourD.e2, false)) H' hx' d hs e
      (by rintro ⟨v, _ | _⟩ <;> simp [sSgn]) (by rintro ⟨v, _ | _⟩ <;> simp [sSgn, sVec])
      ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ U,
    flatMatD_tw (g := Prod.fst) (n := (FourD.nP, false)) (nb := (FourD.nM, false))
      (e₁ := (FourD.e1, false)) (e₂ := (FourD.e2, false)) H hx d one_ne_zero 1
      (by simp) (by simp) ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ U, hl, one_smul]

/-- **[R.15a.3.p2.v59i]** Products of related flat lines. -/
theorem FRel.mul {e : Equiv.Perm ℕ} {s s' : ℂ} {a a' b b' : List (FTerm (Fin 4 → ℂ))}
    (h : FRel e s a a') (h' : FRel e s' b b') : FRel e (s * s') (fmul a b) (fmul a' b') := by
  obtain ⟨U, rfl, rfl⟩ := h
  obtain ⟨U', rfl, rfl⟩ := h'
  refine ⟨fmul U U', ?_, ?_⟩ <;>
  · simp only [fmul, List.map_flatMap, List.flatMap_map, List.map_map]
    refine congrArg (List.flatMap · U) (funext fun t => List.map_congr_left fun u _ => ?_)
    refine Prod.ext ?_ (by simp [ftTw])
    simp only [Function.comp_apply, ftTw, wsg_append]
    ring

/-- **[R.15a.3.p2.v59i]** Sums of related flat lines. -/
theorem FRel.append {e : Equiv.Perm ℕ} {s : ℂ} {a a' b b' : List (FTerm (Fin 4 → ℂ))}
    (h : FRel e s a a') (h' : FRel e s b b') : FRel e s (a ++ b) (a' ++ b') := by
  obtain ⟨U, rfl, rfl⟩ := h
  obtain ⟨U', rfl, rfl⟩ := h'
  exact ⟨U ++ U', by simp, by simp⟩

/-- **[R.15a.3.p2.v59i]** Scalar multiples of related flat lines, with a factor on the right. -/
theorem FRel.smul {e : Equiv.Perm ℕ} {s : ℂ} {a a' : List (FTerm (Fin 4 → ℂ))}
    (h : FRel e s a a') (c r : ℂ) : FRel e (r * s) (fsmul c a) (fsmul (r * c) a') := by
  obtain ⟨U, rfl, rfl⟩ := h
  refine ⟨fsmul c U, ?_, ?_⟩ <;>
  · simp only [fsmul, List.map_map]
    refine List.map_congr_left fun u _ => Prod.ext ?_ rfl
    simp only [Function.comp_apply, ftTw]
    ring

/-- **[R.15a.3.p2.v59i]** A flat line whose labels are fixed by `e` is related to itself. -/
theorem FRel.refl {e : Equiv.Perm ℕ} (ts : List (FTerm (Fin 4 → ℂ)))
    (h : ∀ t ∈ ts, ∀ k, Atom.idx k ∈ t.2 → e k = k) : FRel e 1 ts ts := by
  have hs : ∀ (χ : SVec → ℂ), (∀ v, χ (v, false) = 1) → ∀ w : List (Atom (Fin 4 → ℂ)),
      wsg χ (w.map (Atom.map fun v => (v, false))) = 1 := by
    intro χ hχ w
    induction w with
    | nil => rfl
    | cons a w ih => cases a <;> simp [Atom.map, Atom.sg, hχ, ih]
  refine ⟨ts.map (ftMap fun v => (v, false)), ?_, ?_⟩ <;>
  · rw [List.map_map]
    refine (List.map_id ts).symm.trans (List.map_congr_left fun t ht => Prod.ext ?_ ?_)
    · simp [ftTw, ftMap, hs, sSgn]
    · simp only [Function.comp_apply, ftTw, ftMap, List.map_map, id]
      refine (List.map_id t.2).symm.trans (List.map_congr_left fun a ha => ?_)
      cases a with
      | vec v => simp [Atom.map, Atom.tw, sVec]
      | lT => rfl
      | idx k => simp [Atom.map, Atom.tw, h t ht k ha]

end DISFact.GE
