import DISFact.Assembly.OrderTwoAntiRevWord
import DISFact.Assembly.UVCatEarsCtFGHint

/-!
# [P4.h13.anti.v.f] Charge conjugation of flat lines

The value [GE.E24g] of a product of lines read backwards. A line is replaced by itself read backwards, with the momentum of the uncut lines
reversed; every vertex and every cut line then gives a factor `-1`.
-/

namespace DISFact.RevWord

open Chain DiracModel4

/-! ### The pipeline [N.E2] -/

section Pipe

/-- **[P4.h13.anti.v.f1]** A common factor passes through the reduction. -/
theorem elimN_scale (d e : ℂ) (n : ℕ) : ∀ t : FTerm (Fin 4 → ℂ), elimN d n (e * t.1, t.2) = (elimN d n t).map fun u => (e * u.1, u.2) := by
  induction n with
  | zero => intro t; simp [elimN]
  | succ n ih =>
    intro t
    cases hp : pickLabel t.2 with
    | none => simp [elimN, hp]
    | some a =>
      have h1 : elimTerm d a (e * t.1, t.2) = (elimTerm d a t).map fun u => (e * u.1, u.2) := by
        unfold elimTerm
        dsimp only
        cases splitPair a t.2 with
        | none => simp
        | some x => simp [mul_assoc]
      simp only [elimN, hp, h1, List.flatMap_map, List.map_flatMap]
      exact congrArg (fun f => List.flatMap f _) (funext fun u => ih u)

/-- **[P4.h13.anti.v.f1]** The value of a scaled reduction. -/
theorem fv_scale (d e c : ℂ) (n : ℕ) (w : List (Atom (Fin 4 → ℂ))) : fv (elimN d n (e * c, w)) = e • fv (elimN d n (c, w)) := by
  rw [elimN_scale d e n (c, w), fv, fv, List.map_map, List.smul_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  simp [mul_smul]

/-- **[P4.h13.anti.v.f1]** The value of joined lists. -/
theorem fv_append (a b : List (FTerm (Fin 4 → ℂ))) : fv (a ++ b) = fv a + fv b := by simp [fv]

/-- **[P4.h13.anti.v.f2]** The value of the pipeline [N.E2], `⊥` if it fails. -/
noncomputable def tot (z d : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) : WithBot (Matrix (Fin 4) (Fin 4) ℂ) :=
  match uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d ts with
  | some w => ((fv w.1 + z • fv w.2 : Matrix (Fin 4) (Fin 4) ℂ) : WithBot _)
  | none => ⊥

/-- **[P4.h13.anti.v.f2]** The pipeline is additive, also when it fails. -/
theorem tot_cons (z d : ℂ) (t : FTerm (Fin 4 → ℂ)) (ts : List (FTerm (Fin 4 → ℂ))) : tot z d (t :: ts) = tot z d [t] + tot z d ts := by
  unfold tot uncrossSplitEps
  cases h1 : cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d t with
  | none => simp [List.mapM_cons, h1]
  | some p =>
    cases h2 : ts.mapM (cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d) with
    | none => simp [List.mapM_cons, h1, h2]
    | some q =>
      simp only [List.mapM_cons, List.mapM_nil, h1, h2, Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.flatMap_append, List.all_append]
      generalize p.1.flatMap (fun t => elimN d t.2.length t) = A0
      generalize p.2.flatMap (fun t => elimN d t.2.length t) = A1
      generalize ((q.map Prod.fst).flatten.flatMap fun t => elimN d t.2.length t) = B0
      generalize ((q.map Prod.snd).flatten.flatMap fun t => elimN d t.2.length t) = B1
      cases A0.all (fun t => labelFree t.2) <;> cases A1.all (fun t => labelFree t.2) <;> cases B0.all (fun t => labelFree t.2) <;>
        cases B1.all (fun t => labelFree t.2) <;>
        simp only [Bool.and_true, Bool.and_false, Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_true, ite_false, WithBot.bot_add, WithBot.add_bot]
      rw [← WithBot.coe_add, fv_append, fv_append]
      congr 1
      module

/-- **[P4.h13.anti.v.f3]** Words without `l̸_T`. -/
theorem tot_zero (z d c : ℂ) {w : List (Atom (Fin 4 → ℂ))} (hp : PairedW w) (h0 : ltCount w = 0) :
    tot z d [(c, w)] = ((fv (elimN d w.length (c, w)) : Matrix (Fin 4) (Fin 4) ℂ) : WithBot _) := by
  obtain ⟨ls, l1, l2, l3⟩ := hp.labels
  have f1 := elimN_labelFree_of_paired d w.length (c, w) ls l1 l3 h0 l2
  have e : (elimN d w.length (c, w)).all (fun t => labelFree t.2) = true := List.all_eq_true.2 f1
  simp [tot, uncrossSplitEps, cdrTermEps, h0, e, fv]

/-- **[P4.h13.anti.v.f3]** Words with an odd number of `l̸_T`, and with too many of them. -/
theorem tot_other (z d c : ℂ) {w : List (Atom (Fin 4 → ℂ))} (h0 : ltCount w ≠ 0) (h2 : ltCount w ≠ 2) :
    tot z d [(c, w)] = if ltCount w % 2 = 1 then 0 else ⊥ := by
  by_cases h1 : ltCount w % 2 = 1
  · simp [tot, uncrossSplitEps, cdrTermEps, h0, h1, fv]
  · simp [tot, uncrossSplitEps, cdrTermEps, h0, h1, h2]

/-- **[P4.h13.anti.v.f4]** The first `l̸_T` of a word. -/
theorem splitLT_eq {L S : List (Atom (Fin 4 → ℂ))} (h : ltCount L = 0) : splitLT (L ++ .lT :: S) = some (L, S) := by
  induction L with
  | nil => simp [splitLT, Atom.isLT]
  | cons a L ih =>
    simp only [ltCount, List.countP_cons] at h ih
    have ha : a.isLT = false := by
      by_contra h'
      simp only [Bool.not_eq_false] at h'
      simp [h'] at h
    simp [splitLT, ha, ih (by omega)]

/-- **[P4.h13.anti.v.f4]** A word with an `l̸_T` splits at the first one. -/
theorem exists_split {w : List (Atom (Fin 4 → ℂ))} (h : ltCount w ≠ 0) : ∃ L S, w = L ++ .lT :: S ∧ ltCount L = 0 := by
  induction w with
  | nil => simp [ltCount] at h
  | cons a w ih =>
    cases a with
    | lT => exact ⟨[], w, rfl, rfl⟩
    | vec v =>
      obtain ⟨L, S, rfl, h1⟩ := ih (by simpa [ltCount, List.countP_cons, Atom.isLT] using h)
      exact ⟨.vec v :: L, S, rfl, by simpa [ltCount, List.countP_cons, Atom.isLT] using h1⟩
    | idx k =>
      obtain ⟨L, S, rfl, h1⟩ := ih (by simpa [ltCount, List.countP_cons, Atom.isLT] using h)
      exact ⟨.idx k :: L, S, rfl, by simpa [ltCount, List.countP_cons, Atom.isLT] using h1⟩

/-- **[P4.h13.anti.v.f4]** The fresh label is not used. -/
theorem fresh_count (w : List (Atom (Fin 4 → ℂ))) : labelCount (freshLabel w) w = 0 := by
  by_contra h
  obtain ⟨t, ht, hl⟩ := List.countP_pos_iff.1 (Nat.pos_of_ne_zero h)
  have hm : freshLabel w ∈ w.filterMap Atom.label? := List.mem_filterMap.2 ⟨t, ht, by rw [(Atom.hasLabel_iff _ t).1 hl]; rfl⟩
  have key : ∀ (l : List ℕ) k, k ∈ l → k ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro k hk
      rcases List.mem_cons.1 hk with rfl | hk
      · exact le_max_left _ _
      · exact (ih k hk).trans (le_max_right _ _)
  have := key _ _ hm
  unfold freshLabel at this
  omega

/-- **[P4.h13.anti.v.f5]** The five terms of [N.E1], with `l̸_T` at the two marked places. -/
noncomputable def five (d k : ℂ) (m f : ℕ) (W : Atom (Fin 4 → ℂ) → Atom (Fin 4 → ℂ) → List (Atom (Fin 4 → ℂ))) : Matrix (Fin 4) (Fin 4) ℂ :=
  fv (elimN d m (k, W (.idx f) (.idx f))) + fv (elimN d m (-k, W (.vec FourD.nP) (.vec FourD.nM))) +
    fv (elimN d m (-k, W (.vec FourD.nM) (.vec FourD.nP))) + fv (elimN d m (k, W (.vec FourD.e1) (.vec FourD.e1))) +
      fv (elimN d m (k, W (.vec FourD.e2) (.vec FourD.e2)))

/-- **[P4.h13.anti.v.f5]** The words of the five terms are paired and have no `l̸_T`. -/
theorem five_words {L M R : List (Atom (Fin 4 → ℂ))} (hp : PairedW (L ++ .lT :: (M ++ .lT :: R))) (hL : ltCount L = 0) (hM : ltCount M = 0)
    (hR : ltCount R = 0) {f : ℕ} (hf : labelCount f (L ++ .lT :: (M ++ .lT :: R)) = 0) :
    (PairedW (L ++ .idx f :: (M ++ .idx f :: R)) ∧ ltCount (L ++ .idx f :: (M ++ .idx f :: R)) = 0) ∧
    ∀ u v : Fin 4 → ℂ, PairedW (L ++ .vec u :: (M ++ .vec v :: R)) ∧ ltCount (L ++ .vec u :: (M ++ .vec v :: R)) = 0 := by
  simp only [ltCount] at hL hM hR
  refine ⟨⟨fun k => ?_, ?_⟩, fun u v => ⟨fun k => ?_, ?_⟩⟩
  · have h := hp k
    simp only [labelCount, List.countP_append, List.countP_cons, Atom.hasLabel] at h hf ⊢
    by_cases hk : f = k
    · subst hk
      simp only [beq_self_eq_true, Bool.false_eq_true, ite_true, ite_false] at hf ⊢
      omega
    · simp only [beq_eq_false_iff_ne.2 hk, Bool.false_eq_true, ite_false] at h ⊢
      omega
  · simp [ltCount, List.countP_append, List.countP_cons, Atom.isLT, hL, hM, hR]
  · have h := hp k
    simp only [labelCount, List.countP_append, List.countP_cons, Atom.hasLabel, Bool.false_eq_true, ite_false] at h ⊢
    omega
  · simp [ltCount, List.countP_append, List.countP_cons, Atom.isLT, hL, hM, hR]

/-- **[P4.h13.anti.v.f5]** The value of a term from its list of words after [N.E1]. -/
theorem tot_list (z d : ℂ) {t : FTerm (Fin 4 → ℂ)} {l : List (FTerm (Fin 4 → ℂ))}
    (hc : cdrTermEps FourD.nP FourD.nM FourD.e1 FourD.e2 d t = some ([], l)) (hf : ∀ u ∈ l, ∀ v ∈ elimN d u.2.length u, labelFree v.2 = true) :
    tot z d [t] = ((z • (l.map fun u => fv (elimN d u.2.length u)).sum : Matrix (Fin 4) (Fin 4) ℂ) : WithBot _) := by
  have ha : (l.flatMap fun u => elimN d u.2.length u).all (fun t => labelFree t.2) = true := by
    refine List.all_eq_true.2 fun v hv => ?_
    obtain ⟨u, hu, hv⟩ := List.mem_flatMap.1 hv
    exact hf u hu v hv
  have hs : ∀ l : List (FTerm (Fin 4 → ℂ)), fv (l.flatMap fun u => elimN d u.2.length u) = (l.map fun u => fv (elimN d u.2.length u)).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons u l ih => rw [List.flatMap_cons, fv_append, ih, List.map_cons, List.sum_cons]
  have h0 : fv [] = 0 := rfl
  unfold tot uncrossSplitEps
  simp only [List.mapM_cons, List.mapM_nil, hc, Option.pure_def, Option.bind_eq_bind, Option.bind_some, List.map_cons, List.map_nil,
    List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append, List.flatMap_nil, ha, ite_true, hs, h0, zero_add]

/-- **[P4.h13.anti.v.f5]** [N.E1] on a word with two `l̸_T`. -/
theorem cdr_two (n nb e₁ e₂ : Fin 4 → ℂ) (d c : ℂ) {L M R : List (Atom (Fin 4 → ℂ))} (hL : ltCount L = 0) (hM : ltCount M = 0) (hR : ltCount R = 0)
    {f : ℕ} (hf : freshLabel (L ++ .lT :: (M ++ .lT :: R)) = f) :
    cdrTermEps n nb e₁ e₂ d (c, L ++ .lT :: (M ++ .lT :: R)) = some ([], [(c / (d - 4), L ++ .idx f :: (M ++ .idx f :: R)),
      (-(c / (d - 4)), L ++ .vec n :: (M ++ .vec nb :: R)), (-(c / (d - 4)), L ++ .vec nb :: (M ++ .vec n :: R)),
      (c / (d - 4), L ++ .vec e₁ :: (M ++ .vec e₁ :: R)), (c / (d - 4), L ++ .vec e₂ :: (M ++ .vec e₂ :: R))]) := by
  have hs : splitLT2 (L ++ Atom.lT :: (M ++ Atom.lT :: R)) = some (L, M, R) := by
    simp only [splitLT2, splitLT_eq hL, splitLT_eq hM, Option.map_some]
  have h2 : ltCount (L ++ Atom.lT :: (M ++ Atom.lT :: R)) = 2 := by
    simp only [ltCount] at hL hM hR
    simp only [ltCount, List.countP_append, List.countP_cons, Atom.isLT, hL, hM, hR, ite_true]
  unfold cdrTermEps
  dsimp only
  rw [h2, hs, hf]
  simp only [OfNat.ofNat_ne_zero, ite_false, Nat.mod_self, zero_ne_one, ite_true]

/-- **[P4.h13.anti.v.f5]** Words with two `l̸_T`. -/
theorem tot_two (z d c : ℂ) {L M R : List (Atom (Fin 4 → ℂ))} (hp : PairedW (L ++ .lT :: (M ++ .lT :: R))) (hL : ltCount L = 0)
    (hM : ltCount M = 0) (hR : ltCount R = 0) {f m : ℕ} (hf : freshLabel (L ++ .lT :: (M ++ .lT :: R)) = f)
    (hm : (L ++ .lT :: (M ++ .lT :: R)).length = m) : tot z d [(c, L ++ .lT :: (M ++ .lT :: R))] =
      ((z • five d (c / (d - 4)) m f fun a b => L ++ a :: (M ++ b :: R) : Matrix (Fin 4) (Fin 4) ℂ) : WithBot _) := by
  obtain ⟨⟨p1, z1⟩, pv⟩ := five_words hp hL hM hR (hf ▸ fresh_count _)
  have hfr : ∀ (u : FTerm (Fin 4 → ℂ)), PairedW u.2 ∧ ltCount u.2 = 0 → ∀ v ∈ elimN d u.2.length u, labelFree v.2 = true := by
    rintro u ⟨hv, h0⟩
    obtain ⟨ls, l1, l2, l3⟩ := hv.labels
    exact elimN_labelFree_of_paired d u.2.length u ls l1 l3 h0 l2
  have hlen : ∀ a b : Atom (Fin 4 → ℂ), (L ++ a :: (M ++ b :: R)).length = m := by
    intro a b; rw [← hm]; simp only [List.length_append, List.length_cons]
  rw [tot_list z d (cdr_two _ _ _ _ d c hL hM hR hf) ?_]
  · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hlen, add_zero, five, add_assoc]
  · intro u hu
    refine hfr u ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact ⟨p1, z1⟩
    all_goals exact pv _ _

/-- **[P4.h13.anti.v.f6]** The term `t'` is `t` read backwards, with the sign `(-1)^{length}` of `tau`, some vectors replaced by their opposites,
and the extra factor `ε`. -/
def RevT (ε : ℂ) (t t' : FTerm (Fin 4 → ℂ)) : Prop :=
  ∃ s w', NegW s t.2 w' ∧ t' = (ε * (s * (-1) ^ t.2.length * t.1), w'.reverse)

/-- **[P4.h13.anti.v.f6] The pipeline on a term read backwards.** -/
theorem tot_rev (z d : ℂ) {ε : ℂ} {t t' : FTerm (Fin 4 → ℂ)} (h : RevT ε t t') (hp : PairedW t.2) :
    tot z d [t'] = (tot z d [t]).map (ε • tau) := by
  obtain ⟨s, w', hN, rfl⟩ := h
  obtain ⟨c, w⟩ := t
  dsimp only at hN hp ⊢
  obtain ⟨d1, d2, d3, d4⟩ := hN.data
  have hp' : PairedW w'.reverse := fun k => by
    have := hp k
    rwa [← d2 k, labelCount, ← List.countP_reverse] at this
  have h3 : ltCount w'.reverse = ltCount w := by rw [← d3, ltCount, ltCount, List.countP_reverse]
  have hl : w'.reverse.length = w.length := by rw [List.length_reverse, d1]
  by_cases h0 : ltCount w = 0
  · rw [tot_zero z d _ hp' (h3.trans h0), tot_zero z d _ hp h0, hl, fv_scale, elim_rev hN hp h0]
    rfl
  by_cases h2 : ltCount w = 2
  · obtain ⟨L, S, rfl, hL⟩ := exists_split h0
    have hS : ltCount S = 1 := by
      simp only [ltCount] at hL
      simp [ltCount, List.countP_append, List.countP_cons, Atom.isLT, hL] at h2 ⊢
      omega
    obtain ⟨M, R, rfl, hM⟩ := exists_split (w := S) (by omega)
    have hR : ltCount R = 0 := by
      simp only [ltCount] at hM
      simp [ltCount, List.countP_append, List.countP_cons, Atom.isLT, hM] at hS ⊢
      omega
    obtain ⟨s1, s2, L', S', rfl, k1, k2, rfl⟩ := hN.split rfl
    obtain ⟨s3, s4, M', R', rfl, k3, k4, rfl⟩ := k2.split rfl
    have e : (L' ++ Atom.lT :: (M' ++ Atom.lT :: R')).reverse = R'.reverse ++ Atom.lT :: (M'.reverse ++ Atom.lT :: L'.reverse) := by simp
    have z0 : ∀ {u u' : List (Atom (Fin 4 → ℂ))} {r : ℂ}, NegW r u u' → ltCount u = 0 → ltCount u'.reverse = 0 := by
      intro u u' r h h0; rw [← h0, ← h.data.2.2.1, ltCount, ltCount, List.countP_reverse]
    have hfl : freshLabel (R'.reverse ++ Atom.lT :: (M'.reverse ++ Atom.lT :: L'.reverse)) = freshLabel (L ++ Atom.lT :: (M ++ Atom.lT :: R)) := by
      rw [← e, freshLabel, freshLabel, ← d4]
      congr 1
      exact List.Perm.foldr_eq (((List.reverse_perm _).filterMap _)) 0
    rw [e] at hp' hl ⊢
    rw [tot_two z d _ hp' (z0 k4 hR) (z0 k3 hM) (z0 k1 hL) hfl hl, tot_two z d _ hp hL hM hR rfl rfl]
    obtain ⟨⟨p1, z1⟩, pv⟩ := five_words hp hL hM hR (fresh_count _)
    set f := freshLabel (L ++ Atom.lT :: (M ++ Atom.lT :: R))
    set m := (L ++ Atom.lT :: (M ++ Atom.lT :: R)).length with hm
    have key : ∀ (a b : Atom (Fin 4 → ℂ)) (k : ℂ), PairedW (L ++ a :: (M ++ b :: R)) → ltCount (L ++ a :: (M ++ b :: R)) = 0 →
        fv (elimN d m (ε * (s1 * (s3 * s4) * (-1) ^ m * k), R'.reverse ++ b :: (M'.reverse ++ a :: L'.reverse))) =
          ε • tau (fv (elimN d m (k, L ++ a :: (M ++ b :: R)))) := by
      intro a b k h1 h2
      have hl : (L ++ a :: (M ++ b :: R)).length = m := by simp [hm]
      have h := elim_rev (k1.append ((k3.append (k4.keep b)).keep a)) h1 h2 d k
      rw [hl] at h
      rw [fv_scale, ← h]
      simp
    rw [WithBot.map_coe]
    refine congrArg WithBot.some ?_
    have g1 := key (.idx f) (.idx f) (c / (d - 4)) p1 z1
    have g2 := key (.vec FourD.nP) (.vec FourD.nM) (-(c / (d - 4))) (pv _ _).1 (pv _ _).2
    have g3 := key (.vec FourD.nM) (.vec FourD.nP) (-(c / (d - 4))) (pv _ _).1 (pv _ _).2
    have g4 := key (.vec FourD.e1) (.vec FourD.e1) (c / (d - 4)) (pv _ _).1 (pv _ _).2
    have g5 := key (.vec FourD.e2) (.vec FourD.e2) (c / (d - 4)) (pv _ _).1 (pv _ _).2
    have c1 : ε * (s1 * (s3 * s4) * (-1) ^ m * (c / (d - 4))) = ε * (s1 * (s3 * s4) * (-1) ^ m * c) / (d - 4) := by ring
    have c2 : ε * (s1 * (s3 * s4) * (-1) ^ m * -(c / (d - 4))) = -(ε * (s1 * (s3 * s4) * (-1) ^ m * c) / (d - 4)) := by ring
    rw [c1] at g1 g4 g5
    rw [c2] at g2 g3
    simp only [five, g1, g2, g3, g4, g5, LinearMap.smul_apply, map_smul, map_add]
    module
  · rw [tot_other z d _ (h3 ▸ h0) (h3 ▸ h2), tot_other z d _ h0 h2, h3]
    split
    · exact (congrArg (WithBot.some) (map_zero (ε • tau))).symm
    · rfl

end Pipe

/-! ### Flat lines -/

section Flat

variable {ε δ : ℂ}

/-- **[P4.h13.anti.v.g1]** The flat line `ts'` is `ts` read backwards, up to the order of its terms, with the factor `ε` [P4.h13.anti.v.f6]. -/
def RevL (ε : ℂ) (ts ts' : List (FTerm (Fin 4 → ℂ))) : Prop := Multiset.Rel (RevT ε) (ts : Multiset (FTerm (Fin 4 → ℂ))) (ts' : Multiset (FTerm (Fin 4 → ℂ)))

/-- **[P4.h13.anti.v.g1]** One atom that is kept. -/
theorem revT_atom (c : ℂ) (a : Atom (Fin 4 → ℂ)) : RevT (-1) (c, [a]) (c, [a]) := ⟨1, [a], .keep a .nil, by simp⟩

/-- **[P4.h13.anti.v.g1]** One slashed vector and its opposite, and `l̸_T` with the opposite coefficient. -/
theorem revT_neg (c : ℂ) (v : Fin 4 → ℂ) : RevT 1 (c, [.vec v]) (c, [.vec ((-1 : ℂ) • v)]) ∧ RevT 1 (c, [.lT]) (-c, [.lT]) :=
  ⟨⟨-1, _, .neg v .nil, by simp⟩, ⟨1, _, .keep _ .nil, by simp⟩⟩

/-- **[P4.h13.anti.v.g1]** The unit line. -/
theorem revL_fone : RevL 1 GE.fone GE.fone := by
  unfold RevL GE.fone
  exact .cons ⟨1, [], .nil, by simp⟩ .zero

/-- **[P4.h13.anti.v.g1]** Lines whose terms are single atoms that are kept. -/
theorem revL_atoms {ts : List (FTerm (Fin 4 → ℂ))} (h : ∀ t ∈ ts, ∃ a, t.2 = [a]) : RevL (-1) ts ts := by
  unfold RevL
  induction ts with
  | nil => exact .zero
  | cons t ts ih =>
    obtain ⟨a, ha⟩ := h t List.mem_cons_self
    obtain ⟨c, w⟩ := t
    obtain rfl : w = [a] := ha
    rw [← Multiset.cons_coe]
    exact .cons (revT_atom c a) (ih fun u hu => h u (List.mem_cons_of_mem _ hu))

/-- **[P4.h13.anti.v.g1]** A scalar factor. -/
theorem RevL.fsmul {ts ts' : List (FTerm (Fin 4 → ℂ))} (h : RevL ε ts ts') (c : ℂ) : RevL ε (GE.fsmul c ts) (GE.fsmul c ts') := by
  unfold RevL GE.fsmul at *
  rw [← Multiset.map_coe, ← Multiset.map_coe, Multiset.rel_map]
  refine h.mono ?_
  rintro t _ t' _ ⟨s, w', hN, rfl⟩
  exact ⟨s, w', hN, Prod.ext (by dsimp only; ring) rfl⟩

/-- **[P4.h13.anti.v.g2]** Products of lines are reversed. -/
theorem RevL.fmul {a a' b b' : List (FTerm (Fin 4 → ℂ))} (h : RevL ε a a') (h' : RevL δ b b') :
    RevL (ε * δ) (GE.fmul a b) (GE.fmul b' a') := by
  have e : ∀ x y : List (FTerm (Fin 4 → ℂ)), ((GE.fmul x y : List _) : Multiset (FTerm (Fin 4 → ℂ))) =
      (x : Multiset (FTerm (Fin 4 → ℂ))).bind fun t => (y : Multiset (FTerm (Fin 4 → ℂ))).map fun u => (t.1 * u.1, t.2 ++ u.2) := by
    intro x y
    simp only [Multiset.map_coe, Multiset.coe_bind, GE.fmul]
  unfold RevL at *
  rw [e, e, Multiset.bind_map_comm (b' : Multiset (FTerm (Fin 4 → ℂ))) (a' : Multiset (FTerm (Fin 4 → ℂ)))]
  refine Multiset.rel_bind (r := RevT ε) ?_ h
  rintro t t' ⟨s, w', hN, rfl⟩
  rw [Multiset.rel_map]
  refine h'.mono ?_
  rintro u _ u' _ ⟨s', v', hN', rfl⟩
  refine ⟨s * s', w' ++ v', hN.append hN', Prod.ext ?_ ?_⟩
  · dsimp only; rw [List.length_append, pow_add]; ring
  · dsimp only; rw [List.reverse_append]

/-- **[P4.h13.anti.v.g2]** An ordered product with one more factor. -/
theorem foldr_snoc (l : List (List (FTerm (Fin 4 → ℂ)))) (x : List (FTerm (Fin 4 → ℂ))) :
    (l ++ [x]).foldr GE.fmul GE.fone = GE.fmul (l.foldr GE.fmul GE.fone) x := by
  induction l with
  | nil => simp [GE.fmul, GE.fone]
  | cons y l ih =>
    simp only [List.cons_append, List.foldr_cons, ih]
    simp only [GE.fmul, List.flatMap_assoc, List.flatMap_map, List.map_flatMap, List.map_map]
    refine List.flatMap_congr fun a _ => List.flatMap_congr fun b _ => List.map_congr_left fun c _ => ?_
    simp [mul_assoc]

/-- **[P4.h13.anti.v.g3] An ordered product of lines read backwards**, `e` the factor of each line. -/
theorem revL_foldr {K : Type*} (e : K → ℂ) (F F' : K → List (FTerm (Fin 4 → ℂ))) (l : List K) (h : ∀ x ∈ l, RevL (e x) (F x) (F' x)) :
    RevL (l.map e).prod ((l.map F).foldr GE.fmul GE.fone) ((l.reverse.map F').foldr GE.fmul GE.fone) := by
  induction l with
  | nil => exact revL_fone
  | cons x l ih =>
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.map_append, List.prod_cons, List.foldr_cons, foldr_snoc]
    exact (h x List.mem_cons_self).fmul (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- **[P4.h13.anti.v.g4]** Joined lines. -/
theorem RevL.append {a a' b b' : List (FTerm (Fin 4 → ℂ))} (h : RevL ε a a') (h' : RevL ε b b') : RevL ε (a ++ b) (a' ++ b') := by
  unfold RevL at *
  rw [← Multiset.coe_add, ← Multiset.coe_add]
  exact h.add h'

/-- **[P4.h13.anti.v.g4]** The value [GE.E24g] as a sum over the terms. -/
theorem flatMatD_eq_tot {nf : ℕ} {Γ : CutGraph nf} (H : GE.HardSplit Γ) (hx : H.extra = true) (d : ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    GE.flatMatD H d ts = (((ts : Multiset (FTerm (Fin 4 → ℂ))).map fun t => if t.1 = 0 then 0 else tot H.lsq d [t]).sum).unbotD 0 := by
  classical
  have h1 : ∀ ts : List (FTerm (Fin 4 → ℂ)), tot H.lsq d (ts.filter fun t => decide (t.1 ≠ 0)) =
      ((ts : Multiset (FTerm (Fin 4 → ℂ))).map fun t => if t.1 = 0 then 0 else tot H.lsq d [t]).sum := by
    intro ts
    induction ts with
    | nil => simp [tot, uncrossSplitEps, fv]
    | cons t ts ih =>
      rw [← Multiset.cons_coe, Multiset.map_cons, Multiset.sum_cons, ← ih]
      by_cases h : t.1 = 0
      · simp [List.filter_cons, h]
      · rw [List.filter_cons, ite_eq_left (by simpa using h), tot_cons, ite_eq_right h]
  have hf : ∀ ts : List (FTerm (Fin 4 → ℂ)), (toWord ts).eval (DiracModelD.rules d) = fv ts := CtGraphs.toWord_eval_eq_fval d
  rw [← h1]
  unfold GE.flatMatD tot
  dsimp only
  rw [hx, ite_eq_left rfl]
  cases uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 d (ts.filter fun t => decide (t.1 ≠ 0)) with
  | none => rfl
  | some w => dsimp only; rw [hf, hf]; rfl

/-- **[P4.h13.anti.v.g5] The value [GE.E24g] of a flat line read backwards.** Every label of a nonzero term occurs twice. -/
theorem flatMatD_rev {nf : ℕ} {Γ Δ : CutGraph nf} (H : GE.HardSplit Γ) (H' : GE.HardSplit Δ) (hx : H.extra = true) (hx' : H'.extra = true)
    (hl : H'.lsq = H.lsq) (d : ℂ) (hε : ε ≠ 0) {ts ts' : List (FTerm (Fin 4 → ℂ))} (h : RevL ε ts ts') (hp : ∀ t ∈ ts, t.1 ≠ 0 → PairedW t.2) :
    GE.flatMatD H' d ts' = ε • tau (GE.flatMatD H d ts) := by
  classical
  rw [flatMatD_eq_tot H' hx', flatMatD_eq_tot H hx, hl]
  have hp' : ∀ t ∈ (ts : Multiset (FTerm (Fin 4 → ℂ))), t.1 ≠ 0 → PairedW t.2 := hp
  unfold RevL at h
  have key : ((ts' : Multiset (FTerm (Fin 4 → ℂ))).map fun t => if t.1 = 0 then 0 else tot H.lsq d [t]).sum =
      (((ts : Multiset (FTerm (Fin 4 → ℂ))).map fun t => if t.1 = 0 then 0 else tot H.lsq d [t]).sum).map (ε • tau) := by
    generalize (ts : Multiset (FTerm (Fin 4 → ℂ))) = m at h hp'
    generalize (ts' : Multiset (FTerm (Fin 4 → ℂ))) = m' at h
    have hz : (0 : WithBot (Matrix (Fin 4) (Fin 4) ℂ)) = WithBot.map (ε • tau) 0 := (congrArg WithBot.some (map_zero (ε • tau))).symm
    induction h with
    | zero => simpa using hz
    | @cons t t' m m' ht _ ih =>
      have h1 := ih fun u hu => hp' u (Multiset.mem_cons_of_mem hu)
      have ha : ∀ x y : WithBot (Matrix (Fin 4) (Fin 4) ℂ), (x + y).map (ε • tau) = x.map (ε • tau) + y.map (ε • tau) := by
        intro x y
        cases x with
        | bot => simp
        | coe x =>
          cases y with
          | bot => simp
          | coe y => rw [← WithBot.coe_add, WithBot.map_coe, WithBot.map_coe, WithBot.map_coe, map_add, WithBot.coe_add]
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, h1, ha]
      congr 1
      have h0 : t'.1 = 0 ↔ t.1 = 0 := by
        obtain ⟨s, w', hN, rfl⟩ := ht
        have hs : s ≠ 0 := fun h => by have := hN.sq; rw [h] at this; simp at this
        simp [hε, hs]
      by_cases hc : t.1 = 0
      · rw [ite_eq_left hc, ite_eq_left (h0.2 hc)]; exact hz
      · rw [ite_eq_right hc, ite_eq_right fun x => hc (h0.1 x)]
        exact tot_rev _ d ht (hp' t (Multiset.mem_cons_self _ _) hc)
  rw [key]
  cases ((ts : Multiset (FTerm (Fin 4 → ℂ))).map fun t => if t.1 = 0 then 0 else tot H.lsq d [t]).sum with
  | bot => simp
  | coe x => rfl

end Flat

end DISFact.RevWord
