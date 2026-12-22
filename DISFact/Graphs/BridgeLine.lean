import DISFact.Graphs.BridgeColor
import DISFact.Graphs.BridgeFour

/-!
# Bridge layer (b3): the `l̸_T`-free part of a flat line in four dimensions ([R.15c.1], B61)

The four-dimensional value of a flat line ([N.U2] in `DiracModelD.rules 4`) at `l̸_T = 0` keeps
exactly its terms without `l̸_T` ([R.15c.1.h152]/[R.15c.1.h153]), is multiplicative for the
product of flat lines [GE.E20] ([R.15c.1.h154]), sends the flat line of a `4 × 4` matrix [GE.E20c]
back to the matrix ([N.F4], [R.15c.1.h155]) and a slashed line momentum [GE.E21b] to its slash.
At the tree split (`dir = 0`) the squared momentum [GE.E21c] is the physical one
([R.15c.1.h156]), so the `l̸_T`-free part of every quark line [GE.E22], cut lines included, is the
four-dimensional quark-line matrix [GE.E10a] ([R.15c.1.h157]).
-/

namespace DISFact

namespace GE

variable {nf : ℕ} {Γ : CutGraph nf}

open Chain

/-- **[R.15c.1.h152] Four-dimensional value of a flat line at `l̸_T = 0`:** the value [N.U2] in
`DiracModelD.rules 4` with label vectors `x` and `l = 0`. -/
noncomputable def fval0 (x : ℕ → Fin 4 → ℂ) (ts : List (FTerm (Fin 4 → ℂ))) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  fsum (DiracModelD.rules 4) x 0 ts

/-- **[R.15c.1.h152]** A word with an `l̸_T` atom has value `0` at `l = 0`. -/
theorem wordEnv_zero_of_ltCount (x : ℕ → Fin 4 → ℂ) :
    ∀ (w : List (Atom (Fin 4 → ℂ))), ltCount w ≠ 0 → wordEnv (DiracModelD.rules 4) x 0 w = 0
  | [], h => absurd rfl h
  | a :: w, h => by
    rw [wordEnv_cons]
    cases a with
    | lT => simp [Atom.vecOf]
    | vec v =>
      rw [wordEnv_zero_of_ltCount x w (by simpa [ltCount, Atom.isLT] using h), mul_zero]
    | idx k =>
      rw [wordEnv_zero_of_ltCount x w (by simpa [ltCount, Atom.isLT] using h), mul_zero]

/-- **[R.15c.1.h153]** The value at `l = 0` only sees the terms without `l̸_T` (the filter of
[R.15c.1.h150]). -/
theorem fval0_filter (x : ℕ → Fin 4 → ℂ) :
    ∀ ts : List (FTerm (Fin 4 → ℂ)),
      fval0 x (ts.filter fun t => ltCount t.2 = 0) = fval0 x ts
  | [] => rfl
  | t :: ts => by
    have ih := fval0_filter x ts
    by_cases h : ltCount t.2 = 0
    · simp only [List.filter_cons, h, decide_true, ↓reduceIte]
      simp only [fval0, fsum_cons] at ih ⊢
      rw [ih]
    · simp only [List.filter_cons, h, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp only [fval0, fsum_cons, wordEnv_zero_of_ltCount x _ h, smul_zero, zero_add]

/-- **[R.15c.1.h154]** The value of a product of flat lines [GE.E20] is the matrix product. -/
theorem fval0_fmul (x : ℕ → Fin 4 → ℂ) (a b : List (FTerm (Fin 4 → ℂ))) :
    fval0 x (fmul a b) = fval0 x a * fval0 x b := by
  have hrow : ∀ (t : FTerm (Fin 4 → ℂ)) (b : List (FTerm (Fin 4 → ℂ))),
      fsum (DiracModelD.rules 4) x 0 (b.map fun u => (t.1 * u.1, t.2 ++ u.2)) =
        (t.1 • wordEnv (DiracModelD.rules 4) x 0 t.2) * fsum (DiracModelD.rules 4) x 0 b := by
    intro t b
    induction b with
    | nil => simp [fsum]
    | cons u b ih =>
      rw [List.map_cons, fsum_cons, fsum_cons, ih, wordEnv_append, mul_add,
        smul_mul_smul_comm]
  induction a with
  | nil => simp [fval0, fsum, fmul]
  | cons t a ih =>
    simp only [fval0, fmul, List.flatMap_cons] at ih ⊢
    rw [fsum_append, ih, hrow, fsum_cons, add_mul]

/-- **[R.15c.1.h154]** The unit flat line [GE.E20a] has value `1`. -/
theorem fval0_fone (x : ℕ → Fin 4 → ℂ) : fval0 x fone = 1 := by
  simp [fval0, fsum, fone]

/-- **[R.15c.1.h154]** Scalar multiples [GE.E20b]. -/
theorem fval0_fsmul (x : ℕ → Fin 4 → ℂ) (c : ℂ) :
    ∀ ts : List (FTerm (Fin 4 → ℂ)), fval0 x (fsmul c ts) = c • fval0 x ts
  | [] => by simp [fval0, fsum, fsmul]
  | t :: ts => by
    have ih := fval0_fsmul x c ts
    simp only [fval0, fsmul, List.map_cons, fsum_cons] at ih ⊢
    rw [ih, smul_add, mul_smul]

/-- **[R.15c.1.h155]** The flat line of a `4 × 4` matrix [GE.E20c] has value the matrix ([N.F4]). -/
theorem fval0_matLine (x : ℕ → Fin 4 → ℂ) (M : Matrix (Fin 4) (Fin 4) ℂ) :
    fval0 x (matLine M) = M := by
  unfold matLine
  split_ifs with h
  · subst h
    exact fval0_fone x
  · rw [fval0, fsum, List.map_ofFn, List.sum_ofFn]
    conv_rhs => rw [← Clifford.expand M]
    refine Finset.sum_congr rfl fun I _ => ?_
    simp only [Function.comp_apply]
    congr 1
    rw [← Clifford.basisMat_eq, Clifford.basisMat, wordEnv, List.map_map]
    rfl

/-- **[R.15c.1.h155]** A slashed line momentum [GE.E21b] has value the slash of its physical
part (the `l̸_T` term drops out at `l = 0`). -/
theorem fval0_momLine (x : ℕ → Fin 4 → ℂ) (t : Term Γ) (H : HardSplit Γ) (h : Fin Γ.g.nH)
    (v : LC) : fval0 x (momLine t H h v) = DiracModel4.γ (cvec v) := by
  simp [fval0, fsum, momLine, wordEnv, Atom.vecOf, rules_γ]

/-- **[R.15c.1.h156]** At `dir = 0` (tree split) the regulated coefficient [GE.E21a] is `0`. -/
theorem ltCoeff_dir_zero (t : Term Γ) (h : Fin Γ.g.nH) : ltCoeff t 0 h = 0 := by
  simp [ltCoeff]

/-- **[R.15c.1.h156]** At `dir = 0` the squared momentum [GE.E21c] is the physical one. -/
theorem sqD_dir_zero (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0) (h : Fin Γ.g.nH) :
    sqD t H h = (LC.dot (t.propMom h H.loops) (t.propMom h H.loops) : ℂ) := by
  simp [sqD, hd, ltCoeff_dir_zero]

/-- **[R.15c.1.h157] Goal (b3), line level:** at `dir = 0` the `l̸_T`-free part of the
`d`-dimensional quark line [GE.E22] (value at `l = 0`, any label vectors) is the
four-dimensional quark-line matrix [GE.E10a] at the physical loop momenta, on target legs, cut
lines (both use the positive-energy slash of the left half-edge, B49) and propagators. -/
theorem fval0_quarkLineD (x : ℕ → Fin 4 → ℂ) (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0)
    (η : ℝ) (ho : Fin Γ.g.nH) :
    fval0 x (quarkLineD t H η ho) = quarkLineMat t H.loops η ho := by
  simp only [quarkLineD, quarkLineMat]
  rw [fval0_fmul, fval0_fmul, fval0_matLine, fval0_matLine, mul_assoc]
  congr 2
  rcases t.res ho with _ | _ | _ | g <;> dsimp only <;> split_ifs <;>
    simp [fval0_fone, fval0_momLine, fval0_fsmul, sqD_dir_zero t hd, rules_γ]

/-- **[R.15c.1.h157]** The same for the terms without `l̸_T` (the filter of [R.15c.1.h150]). -/
theorem fval0_quarkLineD_filter (x : ℕ → Fin 4 → ℂ) (t : Term Γ) {H : HardSplit Γ}
    (hd : H.dir = 0) (η : ℝ) (ho : Fin Γ.g.nH) :
    fval0 x ((quarkLineD t H η ho).filter fun s => ltCount s.2 = 0) =
      quarkLineMat t H.loops η ho := by
  rw [fval0_filter, fval0_quarkLineD x t hd]

/-- **[R.15c.1.h158]** Value of a fold of flat-line products [GE.E20]: the product of the values. -/
theorem fval0_foldr_fmul (x : ℕ → Fin 4 → ℂ) :
    ∀ Ls : List (List (FTerm (Fin 4 → ℂ))),
      fval0 x (Ls.foldr fmul fone) = (Ls.map (fval0 x)).prod
  | [] => fval0_fone x
  | L :: Ls => by
    rw [List.foldr_cons, fval0_fmul, fval0_foldr_fmul x Ls, List.map_cons, List.prod_cons]

/-- **[R.15c.1.h158]** Value of a concatenation: the sum of the values. -/
theorem fval0_append (x : ℕ → Fin 4 → ℂ) (a b : List (FTerm (Fin 4 → ℂ))) :
    fval0 x (a ++ b) = fval0 x a + fval0 x b := by
  simp [fval0, fsum]

/-- **[R.15c.1.h159]** Value of the chain line [GE.E24d]: the coefficient of the gluon choice times
the ordered product of the values of the chain factors [GE.E24f]. -/
theorem fval0_chainLineD (x : ℕ → Fin 4 → ℂ) (t : Term Γ) (H : HardSplit Γ) (η : ℝ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    fval0 x (chainLineD t H η pm hs ch) =
      (ch.map fun e => e.2.1).prod • ((chainElemsD t H η pm hs ch).map (fval0 x)).prod := by
  rw [chainLineD, fval0_fsmul, fval0_foldr_fmul]

/-- **[R.15c.1.h160] Goal (b3), chain level:** at `dir = 0` the ordered product of the values of
the chain factors [GE.E24f] along `h₀ :: rest` is the product of the four-dimensional quark-line
matrices [GE.E10a] and of the values of the vertex lines [GE.E24c] (plus counterterm lines
[GE.E24i]), rows at the end of the flow. -/
theorem fval0_chainElemsD (x : ℕ → Fin 4 → ℂ) (t : Term Γ) {H : HardSplit Γ} (hd : H.dir = 0)
    (η : ℝ) (pm : PhotonMode) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) :
    ((chainElemsD t H η pm (h0 :: rest) ch).map (fval0 x)).prod =
      (rest.reverse.map fun ho => quarkLineMat t H.loops η ho *
        (fval0 x (vertexLineD t pm ch (Γ.g.vtx ho)) + fval0 x (ctVertexLineD t H pm ho))).prod *
        quarkLineMat t H.loops η h0 := by
  have key : ∀ l : List (Fin Γ.g.nH),
      ((l.flatMap fun ho => [quarkLineD t H η ho,
          vertexLineD t pm ch (Γ.g.vtx ho) ++ ctVertexLineD t H pm ho]).map (fval0 x)).prod =
        (l.map fun ho => quarkLineMat t H.loops η ho *
          (fval0 x (vertexLineD t pm ch (Γ.g.vtx ho)) + fval0 x (ctVertexLineD t H pm ho))).prod := by
    intro l
    induction l with
    | nil => rfl
    | cons ho l ih =>
      rw [List.flatMap_cons, List.map_append, List.prod_append, ih, List.map_cons, List.prod_cons]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        fval0_quarkLineD x t hd, fval0_append, mul_assoc]
  simp only [chainElemsD, List.map_append, List.prod_append, key, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one, fval0_quarkLineD x t hd]

/-- **[R.15c.1.h160]** Off the counterterm kinds the counterterm line [GE.E24i] is empty. -/
theorem ctVertexLineD_eq_nil (t : Term Γ) (H : HardSplit Γ) (pm : PhotonMode) (ho : Fin Γ.g.nH)
    (hq : ∀ f j, Γ.g.kind (Γ.g.vtx ho) ≠ .ctQuark f j)
    (hc : ∀ f j, Γ.g.kind (Γ.g.vtx ho) ≠ .ctCurrent f j) :
    ctVertexLineD t H pm ho = [] := by
  unfold ctVertexLineD
  split
  · rename_i heq
    exact absurd heq (hq _ _)
  · rename_i heq
    exact absurd heq (hc _ _)
  · rfl

/-- **[R.15c.1.h161] [GE.E24g] at `d = 4` as a contraction of the value at `l̸_T = 0`:** in the
scheme `r = 2`, if the pipeline succeeds and every term without `l̸_T` carries the same labels
`ℓs`, each exactly twice, then the flat-line reduction is the four-dimensional contraction [N.U9]
of the labels `ℓs` in the value [R.15c.1.h152] of the whole line. -/
theorem flatMatD_four_semF_fval0 (H : HardSplit Γ) (hx : H.extra = true)
    (ts : List (FTerm (Fin 4 → ℂ))) {w₀ w₁ : List (FTerm (Fin 4 → ℂ))}
    (h : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4 ts = some (w₀, w₁))
    (ℓs : List ℕ) (x : ℕ → Fin 4 → ℂ) (hnd : ℓs.Nodup)
    (hc : ∀ t ∈ ts, ltCount t.2 = 0 → ∀ k, labelCount k t.2 = if k ∈ ℓs then 2 else 0)
    (hlen : ∀ t ∈ ts, ltCount t.2 = 0 → ℓs.length ≤ t.2.length) :
    flatMatD H 4 ts = semF ℓs (fun y => fval0 y ts) x := by
  rw [flatMatD_four_extra_semF H hx ts h (fun _ => ℓs) x 0 (fun _ _ _ => hnd) hc hlen]
  have hf : (fun y => fval0 y ts) = fun y =>
      ((ts.filter fun t => ltCount t.2 = 0).map fun t =>
        t.1 • wordEnv (DiracModelD.rules 4) y 0 t.2).sum := by
    funext y
    rw [← fval0_filter y ts]
    rfl
  rw [hf, semF_sum]

/-- **[R.15c.1.h162]** Without inner gluon lines [GE.E24k] (the chains of the `k ≤ 1` graphs:
handbag, target-gluon graphs) [GE.E24l] is the reduction of the one chain line with the target
gluon entries [GE.E24m]. -/
theorem chainMatTD_of_innerGluonReps_nil (t : Term Γ) (H : HardSplit Γ) (η : ℝ) (d : ℂ)
    (pm : PhotonMode) (hs : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (hin : innerGluonReps (Γ := Γ) = []) :
    chainMatTD t H η d pm hs μT =
      flatMatD H d (chainLineD t H η pm hs ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))) := by
  simp [chainMatTD, hin, List.sections]

/-- **[R.15c.1.h162]** The target gluon entries [GE.E24m] have coefficient `1`. -/
theorem prod_tgtGluonEntry_coeff (μT : Fin Γ.g.nH → Fin 4) :
    (((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)).map fun e => e.2.1).prod = 1 := by
  rw [List.map_map]
  refine List.prod_eq_one fun c hc => ?_
  obtain ⟨h, -, rfl⟩ := List.mem_map.1 hc
  rfl

/-- **[R.15c.1.h163] Flat side of the Dirac identity of [R.15c.1.h143]** (chains without inner
gluon lines, tree split `⟨0, L, 0, true⟩`, `d = 4`): when the pipeline succeeds and the terms
without `l̸_T` all carry the labels `ℓs` (the photon label in the metric mode, none in the
momentum mode), the chain matrix [GE.E24l] is the contraction of `ℓs` in the ordered product of
the four-dimensional quark-line matrices [GE.E10a] and the vertex-line values. -/
theorem chainMatTD_four_tree (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH)) (μT : Fin Γ.g.nH → Fin 4)
    (hin : innerGluonReps (Γ := Γ) = []) {w₀ w₁ : List (FTerm (Fin 4 → ℂ))}
    (h : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4
      (chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))) = some (w₀, w₁))
    (ℓs : List ℕ) (x : ℕ → Fin 4 → ℂ) (hnd : ℓs.Nodup)
    (hc : ∀ s ∈ chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)),
      ltCount s.2 = 0 → ∀ k, labelCount k s.2 = if k ∈ ℓs then 2 else 0)
    (hlen : ∀ s ∈ chainLineD t ⟨0, L, 0, true⟩ η pm (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT)),
      ltCount s.2 = 0 → ℓs.length ≤ s.2.length) :
    chainMatTD t ⟨0, L, 0, true⟩ η 4 pm (h0 :: rest) μT =
      semF ℓs (fun y =>
        (rest.reverse.map fun ho => quarkLineMat t L η ho *
          (fval0 y (vertexLineD t pm ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry μT))
              (Γ.g.vtx ho)) +
            fval0 y (ctVertexLineD t ⟨0, L, 0, true⟩ pm ho))).prod *
          quarkLineMat t L η h0) x := by
  rw [chainMatTD_of_innerGluonReps_nil t _ η 4 pm _ μT hin,
    flatMatD_four_semF_fval0 _ rfl _ h ℓs x hnd hc hlen]
  congr 1
  funext y
  rw [fval0_chainLineD, prod_tgtGluonEntry_coeff, one_smul,
    fval0_chainElemsD y t (H := ⟨0, L, 0, true⟩) rfl]

/-- **[R.15c.1.h164] Photon vertex, flat side:** the value [R.15c.1.h152] of the vertex line
[GE.E24c] at a `current f` vertex is `c γ(x)` with the side-conjugated coupling `c` of `+i e Q_f`
(`e = 1`) and `x` the photon label's vector (metric mode) or `t.kin.projectorP` (momentum mode). -/
theorem fval0_vertexLineD_current (y : ℕ → Fin 4 → ℂ) (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} {f : Fin nf}
    (hv : Γ.g.kind v = .current f) :
    fval0 y (vertexLineD t pm ch v) =
      Chain.sideConj (Γ.side v) (Complex.I * 1 * (t.kin.charge f : ℂ)) •
        DiracModel4.γ (match pm with
          | .metric => y Γ.g.nH
          | .momenta => cvec t.kin.projectorP) := by
  cases pm <;>
    simp [vertexLineD, hv, Model.SM.lineRule, fval0, fsum, fsmul, wordEnv, Atom.vecOf, rules_γ]

/-- **[R.15c.1.h164] Photon vertex, graph side:** the Dirac part [R.15c.1.h137] of a `current f`
vertex is the entry `[out, in]` of `c γ(e_ρ)`, `c` as in the flat side and `ρ` the photon label of
its side of the cut. -/
theorem vertexDirac_current (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    {v : Fin Γ.g.nV} {f : Fin nf} (hv : Γ.g.kind v = .current f) {hOut hIn : Fin Γ.g.nH}
    (h1 : slotHE Γ v [.antiquark f, .quark f] 1 = some hOut)
    (h0 : slotHE Γ v [.antiquark f, .quark f] 0 = some hIn) :
    vertexDirac t σ ℓ ρL ρR v =
      (Chain.sideConj (Γ.side v) (Complex.I * 1 * (t.kin.charge f : ℂ)) •
        DiracModel4.γ (Chain.basisSlot (if Γ.side v then ρL else ρR)))
        (spin4 (Γ.g.field hOut) (σ hOut).1) (spin4 (Γ.g.field hIn) (σ hIn).1) := by
  simp [vertexDirac, hv, isPdfOp, Model.SM.slotKinds, Model.SM.lineRule, h1, h0,
    Chain.LineElem.toWord, rules_γ]

/-- **[R.15c.1.h165] Quark–gluon vertex, flat side:** at a `qqg f` vertex whose gluon line enters
the choice `ch` with the same flat line `w` at both ends (the target gluon entries [GE.E24m]),
the vertex line [GE.E24c] has value `c · val(w)`, `c` the side-conjugated `+i g_s` (`g_s = 4π`). -/
theorem fval0_vertexLineD_qqg (y : ℕ → Fin 4 → ℂ) (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} {f : Fin nf}
    (hv : Γ.g.kind v = .qqg f) {hg r : Fin Γ.g.nH} {c : ℂ} {w : List (FTerm (Fin 4 → ℂ))}
    (hgl : findField Γ v .gluon 0 = some hg)
    (hfind : ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) =
      some (r, (c, GEnd.lin w, GEnd.lin w))) :
    fval0 y (vertexLineD t pm ch v) =
      Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) • fval0 y w := by
  unfold vertexLineD
  simp [hv, Model.SM.lineRule, Model.SM.qqg, Model.SM.V_74, Model.SM.GC_11, hgl, hfind,
    fval0_fsmul]

/-- **[R.15c.1.h165] Quark–gluon vertex, graph side:** the Dirac part [R.15c.1.h137] of a `qqg f`
vertex is the entry `[out, in]` of `c γ(e_μ)`, `c` as in the flat side and `μ` the Lorentz label of
its gluon half-edge. -/
theorem vertexDirac_qqg (t : Term Γ) (σ : Assign Γ) (ℓ : FullLoop Γ) (ρL ρR : Fin 4)
    {v : Fin Γ.g.nV} {f : Fin nf} (hv : Γ.g.kind v = .qqg f) {hOut hIn hg : Fin Γ.g.nH}
    (h1 : slotHE Γ v [.antiquark f, .quark f, .gluon] 1 = some hOut)
    (h0 : slotHE Γ v [.antiquark f, .quark f, .gluon] 0 = some hIn)
    (h2 : slotHE Γ v [.antiquark f, .quark f, .gluon] 2 = some hg) :
    vertexDirac t σ ℓ ρL ρR v =
      (Chain.sideConj (Γ.side v) (Complex.I * ((4 * Real.pi : ℝ) : ℂ)) •
        DiracModel4.γ (Chain.basisSlot (spin4 (Γ.g.field hg) (σ hg).1)))
        (spin4 (Γ.g.field hOut) (σ hOut).1) (spin4 (Γ.g.field hIn) (σ hIn).1) := by
  simp [vertexDirac, hv, isPdfOp, Model.SM.slotKinds, Model.SM.lineRule, Model.SM.qqg,
    Model.SM.V_74, Model.SM.GC_11, h1, h0, h2, Chain.LineElem.toWord, rules_γ]

end GE

end DISFact
