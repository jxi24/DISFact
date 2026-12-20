import DISFact.Graphs.BridgeLine
import DISFact.Graphs.RegionMatPoly

/-!
# Bridge layer (b4): internal spin sums along a chain ([R.15c.1], B61)

The Dirac sum [R.15c.1.h142] sums the internal spin labels of a DIS term over the assignments
that project to a target-spin assignment `σ`. This file turns that fibre sum into a sum over spin
functions `s : half-edges → Fin 4` that are free on the non-target half-edges with a spin label
and fixed (to `σ`'s labels) elsewhere ([R.15c.1.h166]–[R.15c.1.h168]), and proves the abstract
contraction rule behind the matrix product along a chain: summing the junction labels of an
alternating product of matrix entries gives the entry of the ordered matrix product
([R.15c.1.h169]–[R.15c.1.h171]). A label fixed by a `δ` (the identity line factor of a target
gluon line) is eliminated by [R.15c.1.h172].
-/

namespace DISFact

open Finset

variable {nf : ℕ}

namespace GE

section Abstract

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **[R.15c.1.h166] Free spin functions:** the spin functions equal to `s0` off the free set
`F`. -/
def freeSet (s0 : ι → Fin 4) (F : Finset ι) : Finset (ι → Fin 4) :=
  univ.filter fun s => ∀ h, h ∉ F → s h = s0 h

/-- **[R.15c.1.h166]** -/
theorem mem_freeSet {s0 s : ι → Fin 4} {F : Finset ι} :
    s ∈ freeSet s0 F ↔ ∀ h, h ∉ F → s h = s0 h := by
  simp [freeSet]

/-- **[R.15c.1.h166]** No free label: the one function `s0`. -/
theorem freeSet_empty (s0 : ι → Fin 4) : freeSet s0 ∅ = {s0} := by
  ext s
  simp [mem_freeSet, funext_iff]

/-- **[R.15c.1.h167] Summing one free label:** the sum over the free spin functions is the sum
over those with one label `e` fewer of the sum over the value at `e`. -/
theorem sum_freeSet_erase (s0 : ι → Fin 4) {F : Finset ι} {e : ι} (he : e ∈ F)
    (G : (ι → Fin 4) → ℂ) :
    ∑ s ∈ freeSet s0 F, G s =
      ∑ s ∈ freeSet s0 (F.erase e), ∑ x : Fin 4, G (Function.update s e x) := by
  refine Eq.trans ?_ (Finset.sum_product' (freeSet s0 (F.erase e)) Finset.univ
    (fun s x => G (Function.update s e x)))
  refine Finset.sum_nbij' (fun s => (Function.update s e (s0 e), s e))
    (fun p => Function.update p.1 e p.2) ?_ ?_ ?_ ?_ ?_
  · intro s hs
    rw [Finset.mem_product]
    refine ⟨mem_freeSet.2 fun h hh => ?_, Finset.mem_univ _⟩
    by_cases hhe : h = e
    · rw [hhe]
      exact Function.update_self _ _ _
    · show Function.update s e (s0 e) h = s0 h
      rw [Function.update_of_ne hhe]
      exact mem_freeSet.1 hs h fun hF => hh (Finset.mem_erase.2 ⟨hhe, hF⟩)
  · intro p hp
    refine mem_freeSet.2 fun h hh => ?_
    have hhe : h ≠ e := fun h' => hh (h' ▸ he)
    rw [Function.update_of_ne hhe]
    exact mem_freeSet.1 (Finset.mem_product.1 hp).1 h fun hF => hh (Finset.mem_of_mem_erase hF)
  · intro s _
    dsimp only
    rw [Function.update_idem, Function.update_eq_self]
  · intro p hp
    have h0 : p.1 e = s0 e :=
      mem_freeSet.1 (Finset.mem_product.1 hp).1 e (Finset.notMem_erase e F)
    refine Prod.ext ?_ ?_
    · dsimp only
      rw [Function.update_idem, ← h0, Function.update_eq_self]
    · exact Function.update_self _ _ _
  · intro s _
    dsimp only
    rw [Function.update_idem, Function.update_eq_self]

/-- **[R.15c.1.h168] A label fixed by a `δ`:** summing a free label `e` against `δ(s e, μ)` sets
it to `μ`. -/
theorem sum_freeSet_delta (s0 : ι → Fin 4) {F : Finset ι} {e : ι} (he : e ∈ F) (μ : Fin 4)
    (K : (ι → Fin 4) → ℂ) :
    ∑ s ∈ freeSet s0 F, (if s e = μ then K s else 0) =
      ∑ s ∈ freeSet s0 (F.erase e), K (Function.update s e μ) := by
  rw [sum_freeSet_erase s0 he]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp [Function.update_self]

/-- **[R.15c.1.h169] Alternating product of matrix entries** along a path of junction labels:
for matrices `M₁ … M_m` (product order) and junctions `c₁ … c_{m−1}`,
`M₁[a, s c₁] · M₂[s c₁, s c₂] ⋯ M_m[s c_{m−1}, b]` (`0` when the lengths do not match). -/
noncomputable def pathProd (s : ι → Fin 4) :
    List (Matrix (Fin 4) (Fin 4) ℂ) → List ι → Fin 4 → Fin 4 → ℂ
  | [M], [], a, b => M a b
  | M :: Ms, c :: cs, a, b => M a (s c) * pathProd s Ms cs (s c) b
  | _, _, _, _ => 0

omit [Fintype ι] [DecidableEq ι] in
/-- **[R.15c.1.h169]** -/
theorem pathProd_cons_cons (s : ι → Fin 4) (M : Matrix (Fin 4) (Fin 4) ℂ)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (c : ι) (cs : List ι) (a b : Fin 4) :
    pathProd s (M :: Ms) (c :: cs) a b = M a (s c) * pathProd s Ms cs (s c) b := by
  cases Ms <;> rfl

omit [Fintype ι] in
/-- **[R.15c.1.h169]** The path product reads `s` only at the junctions. -/
theorem pathProd_update (s : ι → Fin 4) (e : ι) (x : Fin 4)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∀ (cs : List ι) (a b : Fin 4), e ∉ cs →
      pathProd (Function.update s e x) Ms cs a b = pathProd s Ms cs a b := by
  induction Ms with
  | nil => intro cs a b _; cases cs <;> rfl
  | cons M Ms ih =>
    intro cs a b he
    cases cs with
    | nil => cases Ms <;> rfl
    | cons c cs =>
      have hce : c ≠ e := fun h => he (h ▸ List.mem_cons_self ..)
      have hc : Function.update s e x c = s c := Function.update_of_ne hce _ _
      rw [pathProd_cons_cons, pathProd_cons_cons, hc, ih cs (s c) b fun h => he (List.mem_cons_of_mem _ h)]

/-- **[R.15c.1.h170] Contraction along a chain:** summing all junction labels (distinct, the free
set) of the alternating product [R.15c.1.h169] gives the entry `[a, b]` of the ordered product
`M₁ ⋯ M_m`. -/
theorem sum_freeSet_pathProd (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) :
    ∀ (cs : List ι) (s0 : ι → Fin 4) (a b : Fin 4), cs.Nodup → cs.length + 1 = Ms.length →
      ∑ s ∈ freeSet s0 cs.toFinset, pathProd s Ms cs a b = Ms.prod a b := by
  induction Ms with
  | nil => intro cs s0 a b _ hl; simp at hl
  | cons M Ms ih =>
    intro cs s0 a b hnd hl
    cases cs with
    | nil =>
      cases Ms with
      | nil =>
        rw [List.toFinset_nil, freeSet_empty, Finset.sum_singleton, List.prod_singleton]
        rfl
      | cons _ _ => simp at hl
    | cons c cs =>
      rw [List.nodup_cons] at hnd
      rw [sum_freeSet_erase s0 (F := (c :: cs).toFinset) (e := c) (by simp), List.toFinset_cons,
        Finset.erase_insert (by simpa using hnd.1)]
      have hstep : ∀ s, ∑ x : Fin 4, pathProd (Function.update s c x) (M :: Ms) (c :: cs) a b =
          ∑ x : Fin 4, M a x * pathProd s Ms cs x b := by
        intro s
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [pathProd_cons_cons, Function.update_self, pathProd_update s c x Ms cs x b hnd.1]
      rw [Finset.sum_congr rfl fun s _ => hstep s, Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [List.prod_cons, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih cs s0 x b hnd.2 (by simpa using hl)]

/-- **[R.15c.1.h171]** Extra free labels that the summand does not read multiply by `4`. Stated
for one label: a free label `e` outside the junctions of a path product. -/
theorem sum_freeSet_insert_unused (s0 : ι → Fin 4) {F : Finset ι} {e : ι} (he : e ∉ F)
    (G : (ι → Fin 4) → ℂ) (hG : ∀ s x, G (Function.update s e x) = G s) :
    ∑ s ∈ freeSet s0 (insert e F), G s = 4 * ∑ s ∈ freeSet s0 F, G s := by
  rw [sum_freeSet_erase s0 (Finset.mem_insert_self e F), Finset.erase_insert he]
  simp [hG, Finset.mul_sum]

/-- **[R.15c.1.h172] Labels fixed by `δ`s, then the chain:** with free labels `gl ++ cs`
(distinct), summing `∏_{g ∈ gl} δ(s g, μ g)` times a path product with junctions `cs` sums the
`δ`-labels away. -/
theorem sum_freeSet_deltas_pathProd (μ : ι → Fin 4) (cs : List ι)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (a b : Fin 4) :
    ∀ (gl : List ι) (s0 : ι → Fin 4), (gl ++ cs).Nodup →
      ∑ s ∈ freeSet s0 (gl ++ cs).toFinset,
          (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b =
        ∑ s ∈ freeSet s0 cs.toFinset, pathProd s Ms cs a b
  | [], s0, _ => by simp
  | g :: gl, s0, hnd => by
    rw [List.cons_append, List.nodup_cons] at hnd
    have hsum : ∀ s : ι → Fin 4,
        ((g :: gl).map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b =
          if s g = μ g then
            (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b
          else 0 := by
      intro s
      rw [List.map_cons, List.prod_cons]
      split_ifs <;> ring
    simp only [List.cons_append, hsum]
    rw [sum_freeSet_delta s0 (F := (g :: (gl ++ cs)).toFinset) (by simp), List.toFinset_cons,
      Finset.erase_insert (by simpa using hnd.1)]
    have hg : ∀ s : ι → Fin 4,
        (gl.map fun g' => if Function.update s g (μ g) g' = μ g' then (1 : ℂ) else 0).prod *
            pathProd (Function.update s g (μ g)) Ms cs a b =
          (gl.map fun g' => if s g' = μ g' then (1 : ℂ) else 0).prod * pathProd s Ms cs a b := by
      intro s
      have hgl : (gl.map fun g' => if Function.update s g (μ g) g' = μ g' then (1 : ℂ) else 0) =
          gl.map fun g' => if s g' = μ g' then (1 : ℂ) else 0 := by
        refine List.map_congr_left fun g' hg' => ?_
        have hne : g' ≠ g := fun h => hnd.1 (List.mem_append_left _ (h ▸ hg'))
        rw [Function.update_of_ne hne]
      rw [hgl, pathProd_update s g (μ g) Ms cs a b
        fun h => hnd.1 (List.mem_append_right _ h)]
    simp only [hg]
    exact sum_freeSet_deltas_pathProd μ cs Ms a b gl s0 hnd.2

/-- **[R.15c.1.h172] Fibre-free form:** free labels `gl ++ cs`, the `δ`-labels `gl` set to `μ`,
the junction labels `cs` contracted: the entry `[a, b]` of the ordered product. -/
theorem sum_freeSet_deltas_pathProd_eq_prod (μ : ι → Fin 4) (cs gl : List ι)
    (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (a b : Fin 4) (s0 : ι → Fin 4)
    (hnd : (gl ++ cs).Nodup) (hl : cs.length + 1 = Ms.length) :
    ∑ s ∈ freeSet s0 (gl ++ cs).toFinset,
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b =
      Ms.prod a b := by
  rw [sum_freeSet_deltas_pathProd μ cs Ms a b gl s0 hnd,
    sum_freeSet_pathProd Ms cs s0 a b (List.nodup_append.1 hnd).2.1 hl]

end Abstract

variable {Γ : CutGraph nf}

/-! ### The flat side as a matrix product with two photon vectors -/

/-- **[R.15c.1.h173] Linear dependence on a vector:** `f u = Σ_ρ u_ρ f(e_ρ)`. -/
def IsLinV (f : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ) : Prop :=
  ∀ u, f u = ∑ ρ : Fin 4, u ρ • f (Pi.single ρ 1)

/-- **[R.15c.1.h173]** A slashed vector is linear in the vector. -/
theorem isLinV_smul_γ (c : ℂ) : IsLinV fun u => c • DiracModel4.γ u := by
  intro u
  have hu : u = ∑ ρ : Fin 4, u ρ • (Pi.single ρ (1 : ℂ) : Fin 4 → ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  dsimp only
  conv_lhs => rw [hu]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [map_smul, smul_comm]

/-- **[R.15c.1.h173]** -/
theorem isLinV_const_mul (C : Matrix (Fin 4) (Fin 4) ℂ) {f : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hf : IsLinV f) : IsLinV fun u => C * f u := by
  intro u
  dsimp only
  rw [hf u, Finset.mul_sum]
  simp only [mul_smul_comm]

/-- **[R.15c.1.h173]** -/
theorem isLinV_mul_const (C : Matrix (Fin 4) (Fin 4) ℂ) {f : (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ}
    (hf : IsLinV f) : IsLinV fun u => f u * C := by
  intro u
  dsimp only
  rw [hf u, Finset.sum_mul]
  simp only [smul_mul_assoc]

/-- **[R.15c.1.h173]** An ordered product with exactly one factor depending on the vector, that
one linearly, is linear in the vector. -/
theorem isLinV_prod {β : Type*} (fs : List β) (F : β → (Fin 4 → ℂ) → Matrix (Fin 4) (Fin 4) ℂ)
    {b0 : β} (hb0 : b0 ∈ fs) (hnd : fs.Nodup)
    (hconst : ∀ b ∈ fs, b ≠ b0 → ∀ u v, F b u = F b v) (hlin : IsLinV (F b0)) :
    IsLinV fun u => (fs.map fun b => F b u).prod := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem hb0
  have hb0n : b0 ∉ pre ++ post := (List.nodup_cons.1 (List.nodup_middle.1 hnd)).1
  have hc : ∀ b ∈ pre ++ post, ∀ u, F b u = F b 0 := by
    intro b hb u
    refine hconst b ?_ (fun h => hb0n (h ▸ hb)) u 0
    rcases List.mem_append.1 hb with h | h
    · exact List.mem_append_left _ h
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)
  obtain ⟨A, hA⟩ : ∃ A, ∀ u, (pre.map fun b => F b u).prod = A :=
    ⟨_, fun u => congrArg List.prod
      (List.map_congr_left fun b hb => hc b (List.mem_append_left _ hb) u)⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ u, (post.map fun b => F b u).prod = B :=
    ⟨_, fun u => congrArg List.prod
      (List.map_congr_left fun b hb => hc b (List.mem_append_right _ hb) u)⟩
  intro u
  simp only [List.map_append, List.map_cons, List.prod_append, List.prod_cons, hA, hB]
  rw [hlin u, Finset.sum_mul, Finset.mul_sum]
  simp only [mul_smul_comm, smul_mul_assoc]

open Chain in
/-- **[R.15c.1.h174] Vertex shapes of the `k ≤ 1` chains:** a `current f` vertex, or a `qqg f`
vertex whose gluon line enters the choice `ch` with a fixed slashed basis vector at both ends
(the target gluon entries [GE.E24m]). -/
def VtxOK (_t : Term Γ) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (v : Fin Γ.g.nV) : Prop :=
  (∃ f, Γ.g.kind v = .current f) ∨
    ∃ (f : Fin nf) (hg r : Fin Γ.g.nH) (μ : Fin 4), Γ.g.kind v = .qqg f ∧
      findField Γ v .gluon 0 = some hg ∧
      ch.find? (fun e => e.1 == hg || Γ.g.pair e.1 == hg) =
        some (r, (1, GEnd.lin [(1, [Atom.vec (basisSlot μ)])],
          GEnd.lin [(1, [Atom.vec (basisSlot μ)])]))

/-- **[R.15c.1.h174] Photon vector of a mode:** the photon label's vector (metric) or `P`
(momenta). -/
noncomputable def photonVec (t : Term Γ) : PhotonMode → (ℕ → Fin 4 → ℂ) → Fin 4 → ℂ
  | .metric, y => y Γ.g.nH
  | .momenta, _ => cvec t.kin.projectorP

/-- **[R.15c.1.h174] Graph-side chain matrix with two photon vectors:** the ordered product of
[R.15c.1.h160], with the left photon vertex slashing `uL` and the right one `uR`. -/
noncomputable def chainMat4 (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (uL uR : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (rest.reverse.map fun ho => quarkLineMat t L η ho *
      fval0 (fun _ => if Γ.side (Γ.g.vtx ho) then uL else uR)
        (vertexLineD t .metric ch (Γ.g.vtx ho))).prod * quarkLineMat t L η h0

open Chain in
/-- **[R.15c.1.h174]** A slashed fixed vector does not read the label vectors. -/
theorem fval0_vec (y y' : ℕ → Fin 4 → ℂ) (c : ℂ) (v : Fin 4 → ℂ) :
    fval0 y [(c, [Atom.vec v])] = fval0 y' [(c, [Atom.vec v])] := by
  simp [fval0, fsum, wordEnv, Atom.vecOf]

/-- **[R.15c.1.h174]** -/
theorem fval0_nil (y : ℕ → Fin 4 → ℂ) : fval0 y [] = 0 := by
  simp [fval0, Chain.fsum]

/-- **[R.15c.1.h175] Vertex values through the photon vector:** at a vertex of shape
[R.15c.1.h174] the value of the vertex line in mode `pm` is the metric-mode value with every label
vector replaced by the photon vector of `pm`. -/
theorem fval0_vertexLineD_vtxOK (t : Term Γ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) {v : Fin Γ.g.nV} (hv : VtxOK t ch v)
    (y : ℕ → Fin 4 → ℂ) :
    fval0 y (vertexLineD t pm ch v) =
      fval0 (fun _ => photonVec t pm y) (vertexLineD t .metric ch v) := by
  rcases hv with ⟨f, hf⟩ | ⟨f, hg, r, μ, hf, hgl, hfind⟩
  · rw [fval0_vertexLineD_current y t pm ch hf, fval0_vertexLineD_current _ t .metric ch hf]
    cases pm <;> rfl
  · rw [fval0_vertexLineD_qqg y t pm ch hf hgl hfind,
      fval0_vertexLineD_qqg _ t .metric ch hf hgl hfind, fval0_vec]

/-- **[R.15c.1.h175]** At a vertex of shape [R.15c.1.h174] the value of the vertex line reads the
label vectors only through the photon vector, and a `qqg` vertex not at all. -/
theorem fval0_vertexLineD_qqg_indep (t : Term Γ) (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd)))
    {v : Fin Γ.g.nV} (hv : VtxOK t ch v) (hnc : ∀ f, Γ.g.kind v ≠ .current f)
    (y y' : ℕ → Fin 4 → ℂ) :
    fval0 y (vertexLineD t .metric ch v) = fval0 y' (vertexLineD t .metric ch v) := by
  rcases hv with ⟨f, hf⟩ | ⟨f, hg, r, μ, hf, hgl, hfind⟩
  · exact absurd hf (hnc f)
  · rw [fval0_vertexLineD_qqg y t _ ch hf hgl hfind,
      fval0_vertexLineD_qqg y' t _ ch hf hgl hfind, fval0_vec]

/-- **[R.15c.1.h175]** -/
theorem VtxOK.not_ct {t : Term Γ} {ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))} {v : Fin Γ.g.nV}
    (hv : VtxOK t ch v) :
    (∀ f j, Γ.g.kind v ≠ .ctQuark f j) ∧ ∀ f j, Γ.g.kind v ≠ .ctCurrent f j := by
  rcases hv with ⟨f, hf⟩ | ⟨f, hg, r, μ, hf, -⟩ <;>
    exact ⟨fun _ _ h => (by rw [hf] at h; cases h), fun _ _ h => (by rw [hf] at h; cases h)⟩

/-- **[R.15c.1.h176] Flat side of the Dirac identity:** for a chain whose vertices have the shapes
[R.15c.1.h174], the ordered product of [R.15c.1.h163] in mode `pm` is the chain matrix
[R.15c.1.h174] with both photon vectors equal to the photon vector of `pm`. -/
theorem chainProd_fval0_eq_chainMat4 (t : Term Γ) (L : FullLoop Γ) (η : ℝ) (pm : PhotonMode)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (hok : ∀ ho ∈ rest, VtxOK t ch (Γ.g.vtx ho)) (y : ℕ → Fin 4 → ℂ) :
    (rest.reverse.map fun ho => quarkLineMat t L η ho *
        (fval0 y (vertexLineD t pm ch (Γ.g.vtx ho)) +
          fval0 y (ctVertexLineD t ⟨0, L, 0, true⟩ pm ho))).prod * quarkLineMat t L η h0 =
      chainMat4 t L η ch h0 rest (photonVec t pm y) (photonVec t pm y) := by
  unfold chainMat4
  refine congrArg (· * quarkLineMat t L η h0)
    (congrArg List.prod (List.map_congr_left fun ho hho => ?_))
  have hv := hok ho (List.mem_reverse.1 hho)
  rw [ctVertexLineD_eq_nil t _ pm ho hv.not_ct.1 hv.not_ct.2, fval0_nil, add_zero,
    fval0_vertexLineD_vtxOK t pm ch hv y]
  simp only [ite_self]

/-- **[R.15c.1.h166] Species with a spin label:** quarks, antiquarks and gluons. -/
def isSpinful : FieldKind nf → Bool
  | .quark _ => true
  | .antiquark _ => true
  | .gluon => true
  | _ => false

/-- **[R.15c.1.h166]** Inverse of `spin4` on the species with a spin label. -/
def ofSpin4 : (f : FieldKind nf) → Fin 4 → f.spinIdx
  | .quark _, i => i
  | .antiquark _, i => i
  | .gluon, i => i
  | .ghost, _ => ()
  | .antighost, _ => ()
  | .eikonal, _ => ()

/-- **[R.15c.1.h166]** -/
theorem ofSpin4_spin4 (f : FieldKind nf) (x : f.spinIdx) : ofSpin4 f (spin4 f x) = x := by
  cases f <;> rfl

/-- **[R.15c.1.h166]** -/
theorem spin4_ofSpin4 (f : FieldKind nf) (hf : isSpinful f = true) (i : Fin 4) :
    spin4 f (ofSpin4 f i) = i := by
  cases f <;> first | rfl | simp [isSpinful] at hf

/-- **[R.15c.1.h166]** -/
theorem spin4_of_not_spinful (f : FieldKind nf) (hf : isSpinful f = false) (x : f.spinIdx) :
    spin4 f x = 0 := by
  cases f <;> first | rfl | simp [isSpinful] at hf

/-- **[R.15c.1.h166] Spin function** of an assignment: the `Fin 4` label at every half-edge. -/
def spinOf (σ : Assign Γ) : Fin Γ.g.nH → Fin 4 := fun h => spin4 (Γ.g.field h) (σ h).1

/-- **[R.15c.1.h166] Free half-edges:** off the target, with a spin label. -/
def freeHE : Finset (Fin Γ.g.nH) :=
  univ.filter fun h => Γ.g.kind (Γ.g.vtx h) ≠ .target ∧ isSpinful (Γ.g.field h) = true

/-- **[R.15c.1.h166]** The assignment with spin function `s` off the target and `σ`'s labels
elsewhere. -/
def liftSpin (σ : Assign Γ) (s : Fin Γ.g.nH → Fin 4) : Assign Γ := fun h =>
  if Γ.g.kind (Γ.g.vtx h) = .target then σ h else (ofSpin4 (Γ.g.field h) (s h), (σ h).2)

/-- **[R.15c.1.h167] The fibre of `tgtProj` as free spin functions:** for a target-spin
assignment `σ`, a sum over the assignments projecting to `σ` of a summand that reads only their
spin function is the sum over the spin functions free on [R.15c.1.h166] `freeHE` and equal to
`σ`'s elsewhere. -/
theorem sum_fibre_eq_sum_freeSet (σ : Assign Γ) (hσ : tgtSpinOnly σ) (F : Assign Γ → ℂ)
    (G : (Fin Γ.g.nH → Fin 4) → ℂ) (hFG : ∀ σ', tgtProj σ' = σ → F σ' = G (spinOf σ')) :
    ∑ σ' ∈ univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), F σ' =
      ∑ s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)), G s := by
  refine Finset.sum_nbij' spinOf (liftSpin σ) ?_ ?_ ?_ ?_ ?_
  · intro σ' hσ'
    have hp : tgtProj σ' = σ := (Finset.mem_filter.1 hσ').2
    refine mem_freeSet.2 fun h hh => ?_
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · simp only [spinOf]
      rw [← hp, tgtProj_of_target σ' ht]
    · have hs : isSpinful (Γ.g.field h) = false := by
        simpa [freeHE, ht] using hh
      simp only [spinOf, spin4_of_not_spinful _ hs]
  · intro s _
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    conv_rhs => rw [← tgtProj_eq_self hσ]
    funext h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · simp [tgtProj, liftSpin, ht]
    · simp [tgtProj, liftSpin, ht]
  · intro σ' hσ'
    have hp : tgtProj σ' = σ := (Finset.mem_filter.1 hσ').2
    funext h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · simp only [liftSpin, ht, ↓reduceIte]
      rw [← hp, tgtProj_of_target σ' ht]
    · simp only [liftSpin, ht, ↓reduceIte, spinOf, ofSpin4_spin4]
      rw [← hp, tgtProj_snd]
  · intro s hs
    funext h
    by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
    · have := mem_freeSet.1 hs h (by simp [freeHE, ht])
      simp only [spinOf, liftSpin, ht, ↓reduceIte] at this ⊢
      exact this.symm
    · cases hsp : isSpinful (Γ.g.field h)
      · have := mem_freeSet.1 hs h (by simp [freeHE, ht, hsp])
        simp only [spinOf, liftSpin, ht, ↓reduceIte, spin4_of_not_spinful _ hsp] at this ⊢
        exact this.symm
      · simp only [spinOf, liftSpin, ht, ↓reduceIte, spin4_ofSpin4 _ hsp]
  · intro σ' hσ'
    exact hFG σ' (Finset.mem_filter.1 hσ').2

/-- **[R.15c.1.h177] Linearity in the left photon vector:** the left photon vertex `hL` is the
only vertex of the chain that reads `uL`. -/
theorem chainMat4_isLinV_left (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (hok : ∀ ho ∈ rest, VtxOK t ch (Γ.g.vtx ho)) (hnd : rest.Nodup) {hL : Fin Γ.g.nH}
    (hLm : hL ∈ rest) (hLs : Γ.side (Γ.g.vtx hL) = true) {fL : Fin nf}
    (hLc : Γ.g.kind (Γ.g.vtx hL) = .current fL)
    (huL : ∀ ho ∈ rest, ho ≠ hL → (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f) →
      Γ.side (Γ.g.vtx ho) = false) (uR : Fin 4 → ℂ) :
    IsLinV fun uL => chainMat4 t L η ch h0 rest uL uR := by
  unfold chainMat4
  refine isLinV_mul_const _ (isLinV_prod rest.reverse (fun ho u => quarkLineMat t L η ho *
    fval0 (fun _ => if Γ.side (Γ.g.vtx ho) then u else uR) (vertexLineD t .metric ch (Γ.g.vtx ho)))
    (List.mem_reverse.2 hLm) (List.nodup_reverse.2 hnd) ?_ ?_)
  · intro ho hho hne u v
    have hm := List.mem_reverse.1 hho
    by_cases hc : ∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f
    · simp only [huL ho hm hne hc, Bool.false_eq_true, ↓reduceIte]
    · simp only [not_exists] at hc
      rw [fval0_vertexLineD_qqg_indep t ch (hok ho hm) hc _
        (fun _ => if Γ.side (Γ.g.vtx ho) then v else uR)]
  · convert isLinV_const_mul (quarkLineMat t L η hL)
      (isLinV_smul_γ (Chain.sideConj (Γ.side (Γ.g.vtx hL)) (Complex.I * 1 * (t.kin.charge fL : ℂ))))
      using 1
    funext u
    rw [fval0_vertexLineD_current _ t .metric ch hLc]
    simp only [hLs, ↓reduceIte]

/-- **[R.15c.1.h177] Linearity in the right photon vector.** -/
theorem chainMat4_isLinV_right (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (hok : ∀ ho ∈ rest, VtxOK t ch (Γ.g.vtx ho)) (hnd : rest.Nodup) {hR : Fin Γ.g.nH}
    (hRm : hR ∈ rest) (hRs : Γ.side (Γ.g.vtx hR) = false) {fR : Fin nf}
    (hRc : Γ.g.kind (Γ.g.vtx hR) = .current fR)
    (huR : ∀ ho ∈ rest, ho ≠ hR → (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f) →
      Γ.side (Γ.g.vtx ho) = true) (uL : Fin 4 → ℂ) :
    IsLinV fun uR => chainMat4 t L η ch h0 rest uL uR := by
  unfold chainMat4
  refine isLinV_mul_const _ (isLinV_prod rest.reverse (fun ho u => quarkLineMat t L η ho *
    fval0 (fun _ => if Γ.side (Γ.g.vtx ho) then uL else u) (vertexLineD t .metric ch (Γ.g.vtx ho)))
    (List.mem_reverse.2 hRm) (List.nodup_reverse.2 hnd) ?_ ?_)
  · intro ho hho hne u v
    have hm := List.mem_reverse.1 hho
    by_cases hc : ∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f
    · simp only [huR ho hm hne hc, ↓reduceIte]
    · simp only [not_exists] at hc
      rw [fval0_vertexLineD_qqg_indep t ch (hok ho hm) hc _
        (fun _ => if Γ.side (Γ.g.vtx ho) then uL else v)]
  · convert isLinV_const_mul (quarkLineMat t L η hR)
      (isLinV_smul_γ (Chain.sideConj (Γ.side (Γ.g.vtx hR)) (Complex.I * 1 * (t.kin.charge fR : ℂ))))
      using 1
    funext u
    rw [fval0_vertexLineD_current _ t .metric ch hRc]
    simp only [hRs, Bool.false_eq_true, ↓reduceIte]

/-- **[R.15c.1.h177] Bilinearity:** from the two linearities, the chain matrix at `(u, v)` is
`Σ_{ρL ρR} u_{ρL} v_{ρR}` times its value at the basis vectors. -/
theorem chainMat4_bilin (t : Term Γ) (L : FullLoop Γ) (η : ℝ)
    (ch : List (Fin Γ.g.nH × (ℂ × GEnd × GEnd))) (h0 : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (hlinL : ∀ uR, IsLinV fun uL => chainMat4 t L η ch h0 rest uL uR)
    (hlinR : ∀ uL, IsLinV fun uR => chainMat4 t L η ch h0 rest uL uR) (u v : Fin 4 → ℂ) :
    chainMat4 t L η ch h0 rest u v = ∑ ρL : Fin 4, ∑ ρR : Fin 4, (u ρL * v ρR) •
      chainMat4 t L η ch h0 rest (Pi.single ρL 1) (Pi.single ρR 1) := by
  have h1 := hlinL v u
  simp only at h1
  rw [h1]
  refine Finset.sum_congr rfl fun ρL _ => ?_
  have h2 := hlinR (Pi.single ρL 1) v
  simp only at h2
  rw [h2, Finset.smul_sum]
  simp only [smul_smul]

open Chain in
/-- **[R.15c.1.h178] The Dirac identity of [R.15c.1.h143] from the graph-side chain identity**
(chains without inner gluon lines, vertex shapes [R.15c.1.h174], one photon vertex on each side
of the cut): if the fibre sum of the Dirac bodies at photon labels `(ρL, ρR)` is the entry of the
chain matrix [R.15c.1.h174] at the basis vectors (the graph side, spin sums along the chain), and
the pipeline hypotheses of [R.15c.1.h163] hold in both photon modes (label `nH` in the metric
mode, none in the momentum mode), then the Dirac sum [R.15c.1.h142] is the entry of
`−a · M_metric + b · M_momenta`. -/
theorem diracSum_eq_of_graph (t : Term Γ) (σ : Assign Γ) (L : FullLoop Γ) (η : ℝ)
    (h0 hk : Fin Γ.g.nH) (rest : List (Fin Γ.g.nH))
    (hin : innerGluonReps (Γ := Γ) = [])
    (hok : ∀ ho ∈ rest,
      VtxOK t ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))) (Γ.g.vtx ho))
    (hnd : rest.Nodup) {hL hR : Fin Γ.g.nH} (hLm : hL ∈ rest) (hRm : hR ∈ rest)
    (hLs : Γ.side (Γ.g.vtx hL) = true) (hRs : Γ.side (Γ.g.vtx hR) = false) {fL fR : Fin nf}
    (hLc : Γ.g.kind (Γ.g.vtx hL) = .current fL) (hRc : Γ.g.kind (Γ.g.vtx hR) = .current fR)
    (hcur : ∀ ho ∈ rest, (∃ f, Γ.g.kind (Γ.g.vtx ho) = .current f) → ho = hL ∨ ho = hR)
    {wM₀ wM₁ wP₀ wP₁ : List (FTerm (Fin 4 → ℂ))}
    (hpM : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4
      (chainLineD t ⟨0, L, 0, true⟩ η .metric (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ)))) = some (wM₀, wM₁))
    (hpP : uncrossSplitEps FourD.nP FourD.nM FourD.e1 FourD.e2 4
      (chainLineD t ⟨0, L, 0, true⟩ η .momenta (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ)))) = some (wP₀, wP₁))
    (hcM : ∀ s ∈ chainLineD t ⟨0, L, 0, true⟩ η .metric (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))),
      ltCount s.2 = 0 → ∀ k, labelCount k s.2 = if k ∈ [Γ.g.nH] then 2 else 0)
    (hlenM : ∀ s ∈ chainLineD t ⟨0, L, 0, true⟩ η .metric (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))),
      ltCount s.2 = 0 → [Γ.g.nH].length ≤ s.2.length)
    (hcP : ∀ s ∈ chainLineD t ⟨0, L, 0, true⟩ η .momenta (h0 :: rest)
        ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))),
      ltCount s.2 = 0 → ∀ k, labelCount k s.2 = if k ∈ ([] : List ℕ) then 2 else 0)
    (hGraph : ∀ ρL ρR : Fin 4,
      ∑ σ' ∈ univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBody t σ' L η ρL ρR =
        chainMat4 t L η ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))) h0 rest
          (Pi.single ρL 1) (Pi.single ρR 1) (spinOf σ (Γ.g.pair hk)) (spinOf σ h0)) :
    diracSum t σ L η =
      ((-(photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).1) •
          chainMatTD t ⟨0, L, 0, true⟩ η 4 .metric (h0 :: rest) (spinOf σ) +
        (photonSplit 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i).2 •
          chainMatTD t ⟨0, L, 0, true⟩ η 4 .momenta (h0 :: rest) (spinOf σ))
        (spinOf σ (Γ.g.pair hk)) (spinOf σ h0) := by
  have hM := chainMatTD_four_tree t L η .metric h0 rest (spinOf σ) hin hpM [Γ.g.nH] (fun _ => 0)
    (List.nodup_singleton _) hcM hlenM
  have hP := chainMatTD_four_tree t L η .momenta h0 rest (spinOf σ) hin hpP [] (fun _ => 0)
    List.nodup_nil hcP (fun _ _ _ => Nat.zero_le _)
  simp only [chainProd_fval0_eq_chainMat4 t L η _ _ h0 rest hok, photonVec, semF,
    Function.update_self] at hM hP
  rw [hM, hP]
  have hbil := chainMat4_bilin t L η ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))) h0
    rest
    (chainMat4_isLinV_left t L η _ h0 rest hok hnd hLm hLs hLc fun ho hm hne hc => by
      rcases hcur ho hm hc with h | h
      · exact absurd h hne
      · rw [h, hRs])
    (chainMat4_isLinV_right t L η _ h0 rest hok hnd hRm hRs hRc fun ho hm hne hc => by
      rcases hcur ho hm hc with h | h
      · rw [h, hLs]
      · exact absurd h hne)
  rw [hbil (cvec t.kin.projectorP) (cvec t.kin.projectorP)]
  unfold diracSum
  simp only [hGraph]
  have hw := sum_photonWeight_mul 4 t.kin.projectorP t.kin.q t.kin.Q t.kin.i (fun ρL ρR =>
    chainMat4 t L η ((tgtGluonReps (Γ := Γ)).map (tgtGluonEntry (spinOf σ))) h0 rest
      (Pi.single ρL 1) (Pi.single ρR 1) (spinOf σ (Γ.g.pair hk)) (spinOf σ h0))
  rw [hw]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, neg_mul,
    mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]

/-- **[R.15c.1.h179]** An assignment in the fibre of `σ` is the lift of its spin function. -/
theorem liftSpin_spinOf {σ σ' : Assign Γ} (hp : tgtProj σ' = σ) : liftSpin σ (spinOf σ') = σ' := by
  funext h
  by_cases ht : Γ.g.kind (Γ.g.vtx h) = .target
  · simp only [liftSpin, ht, ↓reduceIte]
    rw [← hp, tgtProj_of_target σ' ht]
  · simp only [liftSpin, ht, ↓reduceIte, spinOf, ofSpin4_spin4]
    rw [← hp, tgtProj_snd]

/-- **[R.15c.1.h179] Graph side of the Dirac identity, from a per-assignment factorization:** if
the free half-edges [R.15c.1.h166] are the `δ`-labels `gl` (chain ends of target gluon lines)
and the junction labels `cs` of the chain, and at every lifted spin function the Dirac body
[R.15c.1.h142] is `∏_{g ∈ gl} δ(s g, μ g)` times the path product [R.15c.1.h169] of the matrices
`Ms`, then the fibre sum of the Dirac bodies is the entry `[a, b]` of `M₁ ⋯ M_m`. -/
theorem fibreSum_diracBody_eq_prod (t : Term Γ) (σ : Assign Γ) (hσ : tgtSpinOnly σ)
    (L : FullLoop Γ) (η : ℝ) (ρL ρR : Fin 4) (gl cs : List (Fin Γ.g.nH))
    (μ : Fin Γ.g.nH → Fin 4) (Ms : List (Matrix (Fin 4) (Fin 4) ℂ)) (a b : Fin 4)
    (hfree : freeHE (Γ := Γ) = (gl ++ cs).toFinset) (hnd : (gl ++ cs).Nodup)
    (hl : cs.length + 1 = Ms.length)
    (hBody : ∀ s ∈ freeSet (spinOf σ) (freeHE (Γ := Γ)),
      diracBody t (liftSpin σ s) L η ρL ρR =
        (gl.map fun g => if s g = μ g then (1 : ℂ) else 0).prod * pathProd s Ms cs a b) :
    ∑ σ' ∈ univ.filter (fun σ' : Assign Γ => tgtProj σ' = σ), diracBody t σ' L η ρL ρR =
      Ms.prod a b := by
  refine ((sum_fibre_eq_sum_freeSet σ hσ (fun σ' => diracBody t σ' L η ρL ρR)
    (fun s => diracBody t (liftSpin σ s) L η ρL ρR) fun σ' hp =>
      (congrArg (fun x => diracBody t x L η ρL ρR) (liftSpin_spinOf hp)).symm).trans
    (Finset.sum_congr rfl hBody)).trans ?_
  rw [hfree]
  exact sum_freeSet_deltas_pathProd_eq_prod μ cs gl Ms a b _ hnd hl

end GE

end DISFact
