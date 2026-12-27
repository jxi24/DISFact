import DISFact.Graphs.TreePdfCollins
import DISFact.Graphs.LowOrderBubbleColor

/-!
# Colour invariance of a blob joined by one gluon ([GE.CZ1])

Infinitesimal colour invariance: `act h m F` changes the label at one half-edge `h` by the matrix
`m`. The generator `genL e` acts on quark (`T^e`), antiquark (`-(T^e)ᵀ`) and gluon (`-i f^{e··}`)
labels. Summed over its half-edges it annihilates each `qqg`, `ggg`, `current` vertex and each line.
Summing by parts over a blob joined to the rest by one gluon `h0`, the generator at `h0` alone
annihilates the colour sum, so the adjoint Casimir `f^{ace} f^{bce} = 3 δ^{ab}` makes the sum `0`.
-/

namespace DISFact

open Complex

namespace GE

/-! ### Abstract networks -/

section Network

variable {H : Type*} [Fintype H] [DecidableEq H] {L : H → Type*} [∀ h, Fintype (L h)]

/-- **[GE.CZ1.h1] One-place action** of a matrix `m` on the label at `h`. -/
def act (h : H) (m : L h → L h → ℂ) (F : (∀ h, L h) → ℂ) (σ : ∀ h, L h) : ℂ :=
  ∑ x, m (σ h) x * F (Function.update σ h x)

/-- **[GE.CZ1.h1]** `F` does not depend on the label at `h`. -/
def Indep (h : H) (F : (∀ h, L h) → ℂ) : Prop :=
  ∀ σ x, F (Function.update σ h x) = F σ

omit [Fintype H] in
/-- **[GE.CZ1.h1]** A factor independent of `h` passes through the action at `h`. -/
theorem act_mul_right {h : H} (m : L h → L h → ℂ) (F : (∀ h, L h) → ℂ) {G : (∀ h, L h) → ℂ}
    (hG : Indep h G) (σ : ∀ h, L h) :
    act h m (fun σ => F σ * G σ) σ = act h m F σ * G σ := by
  simp only [act, Finset.sum_mul, hG σ, mul_assoc]

/-- **[GE.CZ1.h2] Summation by parts**: the adjoint of the action is the transposed action. -/
theorem sum_act_mul (h : H) (m : L h → L h → ℂ) (F G : (∀ h, L h) → ℂ) :
    ∑ σ, act h m F σ * G σ = ∑ σ, F σ * act h (fun a b => m b a) G σ := by
  simp only [act, Finset.sum_mul, Finset.mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let i : (∀ h, L h) × L h → (∀ h, L h) × L h := fun p => (Function.update p.1 h p.2, p.1 h)
  have hi : Function.Involutive i := fun p => by simp [i]
  refine Fintype.sum_equiv hi.toPerm _ _ fun p => ?_
  simp only [Function.Involutive.coe_toPerm, i, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  ring

omit [Fintype H] in
/-- **[GE.CZ1.h3] A product of invariant local factors is invariant**: the half-edges of `T` are
distributed by `φ` over the factors `j ∈ J`. -/
theorem sum_act_prod {J : Type*} [DecidableEq J] (T : Finset H) (J0 : Finset J) (φ : H → J)
    (F : J → (∀ h, L h) → ℂ) (m : ∀ h, L h → L h → ℂ) (hφ : ∀ h ∈ T, φ h ∈ J0)
    (hind : ∀ h ∈ T, ∀ j ∈ J0, φ h ≠ j → Indep h (F j))
    (hinv : ∀ j ∈ J0, ∀ σ, ∑ h ∈ T.filter (fun h => φ h = j), act h (m h) (F j) σ = 0)
    (σ : ∀ h, L h) :
    ∑ h ∈ T, act h (m h) (fun σ => ∏ j ∈ J0, F j σ) σ = 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to hφ]
  refine Finset.sum_eq_zero fun j hj => ?_
  have h1 : ∀ h ∈ T.filter (fun h => φ h = j), act h (m h) (fun σ => ∏ j ∈ J0, F j σ) σ =
      act h (m h) (F j) σ * ∏ k ∈ J0.erase j, F k σ := by
    intro h hh
    obtain ⟨hT, rfl⟩ := Finset.mem_filter.1 hh
    have he : (fun σ => ∏ j ∈ J0, F j σ) = fun σ => F (φ h) σ * ∏ k ∈ J0.erase (φ h), F k σ :=
      funext fun σ => (Finset.mul_prod_erase J0 (fun j => F j σ) hj).symm
    rw [he]
    exact act_mul_right (m h) (F (φ h)) (fun σ x => Finset.prod_congr rfl fun k hk =>
      hind h hT k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk).symm σ x) σ
  rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, hinv j hj, zero_mul]

/-- **[GE.CZ1.h4] An invariant network with one open adjoint leg vanishes.** `W` (vertices) is
annihilated by the generators `Y e` on `T0 ∪ {h0}`, `P` (lines) by the transposed ones on `T0`;
`g` (the rest) sees only `h0`, where the Casimir of `Y` is `c ≠ 0`. -/
theorem network_sum_eq_zero {E : Type*} [Fintype E] [∀ h, DecidableEq (L h)] (h0 : H)
    (T0 : Finset H) (hT0 : h0 ∉ T0) (Y : E → ∀ h, L h → L h → ℂ) (W P g : (∀ h, L h) → ℂ)
    (hW : ∀ e σ, ∑ h ∈ insert h0 T0, act h (Y e h) W σ = 0)
    (hP : ∀ e σ, ∑ h ∈ T0, act h (fun a b => Y e h b a) P σ = 0)
    (hP0 : Indep h0 P) (hg : ∀ h ∈ T0, Indep h g) {c : ℂ} (hc : c ≠ 0)
    (hcas : ∀ x z, ∑ e, ∑ y, Y e h0 y x * Y e h0 z y = if x = z then c else 0) :
    ∑ σ, W σ * P σ * g σ = 0 := by
  have step : ∀ e (g : (∀ h, L h) → ℂ), (∀ h ∈ T0, Indep h g) →
      ∑ σ, act h0 (fun a b => Y e h0 b a) g σ * (P σ * W σ) = 0 := by
    intro e g hg
    have h1 : ∑ σ, act h0 (fun a b => Y e h0 b a) g σ * (P σ * W σ) =
        ∑ σ, (g σ * P σ) * act h0 (Y e h0) W σ := by
      rw [← sum_act_mul h0 (fun a b => Y e h0 b a) (fun σ => g σ * P σ) W]
      exact Finset.sum_congr rfl fun σ _ => by rw [act_mul_right _ _ hP0]; ring
    have h2 : ∑ h ∈ T0, ∑ σ, (g σ * P σ) * act h (Y e h) W σ = 0 := by
      calc _ = ∑ h ∈ T0, ∑ σ, act h (fun a b => Y e h b a) P σ * (g σ * W σ) := by
            refine Finset.sum_congr rfl fun h hh => ?_
            have := sum_act_mul h (fun a b => Y e h b a) (fun σ => P σ * g σ) W
            simp only [act_mul_right _ _ (hg h hh)] at this
            simpa only [mul_comm (g _) (P _), mul_assoc] using this.symm
        _ = 0 := by
            rw [Finset.sum_comm]
            exact Finset.sum_eq_zero fun σ _ => by rw [← Finset.sum_mul, hP, zero_mul]
    have h3 : ∑ h ∈ insert h0 T0, ∑ σ, (g σ * P σ) * act h (Y e h) W σ = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun σ _ => by rw [← Finset.mul_sum, hW, mul_zero]
    rw [Finset.sum_insert hT0, h2, add_zero] at h3
    rw [h1, h3]
  have hcasg : ∀ σ, ∑ e, act h0 (fun a b => Y e h0 b a) (act h0 (fun a b => Y e h0 b a) g) σ =
      c * g σ := by
    intro σ
    simp only [act, Function.update_self, Function.update_idem, Finset.mul_sum, ← mul_assoc]
    calc _ = ∑ z, (∑ e, ∑ y, Y e h0 y (σ h0) * Y e h0 z y) * g (Function.update σ h0 z) := by
          simp only [Finset.sum_mul]
          symm
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_comm
      _ = c * g σ := by simp [hcas]
  have hact : ∀ e, ∀ h ∈ T0, Indep h (act h0 (fun a b => Y e h0 b a) g) := by
    intro e h hh σ x
    have hne : h0 ≠ h := fun he => hT0 (he ▸ hh)
    simp only [act, Function.update_of_ne hne]
    exact Finset.sum_congr rfl fun y _ => by
      rw [Function.update_comm hne.symm, hg h hh]
  have hfin : c * ∑ σ, W σ * P σ * g σ = 0 := by
    calc _ = ∑ e, ∑ σ, act h0 (fun a b => Y e h0 b a) (act h0 (fun a b => Y e h0 b a) g) σ *
          (P σ * W σ) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun σ _ => by rw [← Finset.sum_mul, hcasg]; ring
      _ = 0 := Finset.sum_eq_zero fun e _ => step e _ (hact e)
  exact (mul_eq_zero.1 hfin).resolve_left hc

end Network

/-! ### Colour algebra -/

/-- **[GE.CZ1.h5]** Antisymmetry of `f^{eac}` in the last two indices. -/
theorem structConst_swap_right (e a c : Model.SM.Adj) :
    SU3.su3.structConst e c a = -SU3.su3.structConst e a c := by
  rw [SU3.su3.structConst_cyclic e c a, SU3.su3.structConst_cyclic c a e,
    SU3.su3.structConst_swap e a c]

/-- **[GE.CZ1.h6] Invariance of `T^a_{ij}`**: `[T^e, T^a] = i f^{eac} T^c`, entrywise. -/
theorem gen_vertex_inv (e a : Model.SM.Adj) (i k : Fin 3) :
    ∑ j, SU3.su3.t e i j * SU3.su3.t a j k + ∑ j, -SU3.su3.t e j k * SU3.su3.t a i j +
      ∑ c, -I * SU3.su3.structConst e a c * SU3.su3.t c i k = 0 := by
  have h := congrFun (congrFun (SU3.su3.comm_eq (by norm_num) e a) i) k
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul] at h
  simp only [neg_mul, Finset.sum_neg_distrib, ← h, mul_comm (SU3.su3.t e _ k)]
  ring

/-- **[GE.CZ1.h7] Jacobi identity**: invariance of `f^{abc}`. -/
theorem structConst_jacobi (e x y z : Model.SM.Adj) :
    ∑ c, -I * SU3.su3.structConst e x c * SU3.su3.structConst c y z +
      ∑ c, -I * SU3.su3.structConst e y c * SU3.su3.structConst x c z +
      ∑ c, -I * SU3.su3.structConst e z c * SU3.su3.structConst x y c = 0 := by
  have hf : ∀ a b c, SU3.su3.structConst a b c =
      SUNGenerators.fTri (SU3.su3.t a) (SU3.su3.t b) (SU3.su3.t c) := fun _ _ _ => rfl
  have hc : ∀ a, ∑ c, (I * SU3.su3.structConst e a c) • SU3.su3.t c =
      SU3.su3.t e * SU3.su3.t a - SU3.su3.t a * SU3.su3.t e :=
    fun a => (SU3.su3.comm_eq (by norm_num) e a).symm
  simp only [neg_mul, Finset.sum_neg_distrib]
  rw [Finset.sum_congr rfl fun c _ => congrArg _ (hf c y z),
    Finset.sum_congr rfl fun c _ => congrArg _ (hf x c z),
    Finset.sum_congr rfl fun c _ => congrArg _ (hf x y c),
    SUNGenerators.fTri_sum_left, SUNGenerators.fTri_sum_mid, SUNGenerators.fTri_sum_right,
    hc, hc, hc]
  generalize SU3.su3.t e = E, SU3.su3.t x = A, SU3.su3.t y = B, SU3.su3.t z = C
  have h : ((E * A - A * E) * B - B * (E * A - A * E)) * C +
      (A * (E * B - B * E) - (E * B - B * E) * A) * C + (A * B - B * A) * (E * C - C * E) =
      E * ((A * B - B * A) * C) - ((A * B - B * A) * C) * E := by noncomm_ring
  have h' := congrArg Matrix.trace h
  rw [Matrix.trace_sub, Matrix.trace_mul_comm E, sub_self, Matrix.trace_add,
    Matrix.trace_add] at h'
  simp only [SUNGenerators.fTri]
  linear_combination (2 * I) * h'

/-! ### Generators on the labels of a graph -/

variable {nf : ℕ} {Γ : CutGraph nf}

/-- **[GE.CZ1.h8] Colour generator** `e` on the colour label of a species: `T^e` on quarks,
`-(T^e)ᵀ` on antiquarks, `-i f^{e··}` on gluons, `0` otherwise. -/
noncomputable def gen (e : Model.SM.Adj) : (f : FieldKind nf) → evColor f → evColor f → ℂ
  | .quark q, x, y => SU3.su3.t e (col3 (.quark q) x) (col3 (.quark q) y)
  | .antiquark q, x, y => -SU3.su3.t e (col3 (.antiquark q) y) (col3 (.antiquark q) x)
  | .gluon, x, y => -I * SU3.su3.structConst e (adjOf .gluon x) (adjOf .gluon y)
  | _, _, _ => 0

/-- **[GE.CZ1.h8]** The generator on a full label (identity on the spin). -/
noncomputable def genL (e : Model.SM.Adj) (h : Fin Γ.g.nH) (x y : HIdx Γ h) : ℂ :=
  if x.1 = y.1 then gen e _ x.2 y.2 else 0

/-- **[GE.CZ1.h9]** In terms of the label `r` (a bijection) the generator on `f` is `m`. -/
def IsGen {A : Type} (e : Model.SM.Adj) (f : FieldKind nf) (r : evColor f → A) (m : A → A → ℂ) :
    Prop := Function.Bijective r ∧ ∀ x y, gen e f x y = m (r x) (r y)

/-- **[GE.CZ1.h9]** The generator on quarks. -/
theorem isGen_quark {f : FieldKind nf} {q : Fin nf} (hf : f = .quark q) (e : Model.SM.Adj) :
    IsGen e f (col3 f) (fun i j => SU3.su3.t e i j) := by
  subst hf; exact ⟨Function.bijective_id, fun _ _ => rfl⟩

/-- **[GE.CZ1.h9]** The generator on antiquarks. -/
theorem isGen_antiquark {f : FieldKind nf} {q : Fin nf} (hf : f = .antiquark q)
    (e : Model.SM.Adj) : IsGen e f (col3 f) (fun i j => -SU3.su3.t e j i) := by
  subst hf; exact ⟨Function.bijective_id, fun _ _ => rfl⟩

/-- **[GE.CZ1.h9]** The generator on gluons. -/
theorem isGen_gluon {f : FieldKind nf} (hf : f = .gluon) (e : Model.SM.Adj) :
    IsGen e f (adjOf f) (fun a c => -I * SU3.su3.structConst e a c) := by
  subst hf; exact ⟨(finCongr (by norm_num)).bijective, fun _ _ => rfl⟩

/-- **[GE.CZ1.h10]** The action of a spin-diagonal matrix is a sum over colour labels. -/
theorem act_spinDiag {A : Type} [Fintype A] {h : Fin Γ.g.nH} {r : evColor (Γ.g.field h) → A}
    (hr : Function.Bijective r) (m : A → A → ℂ) {M : HIdx Γ h → HIdx Γ h → ℂ}
    (hM : ∀ x y, M x y = if x.1 = y.1 then m (r x.2) (r y.2) else 0) {F : Assign Γ → ℂ}
    {σ : Assign Γ} (Φ : A → ℂ) (hF : ∀ x, F (Function.update σ h x) = Φ (r x.2)) :
    act h M F σ = ∑ j, m (r (σ h).2) j * Φ j := by
  simp only [act, hM, hF]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single (σ h).1 (fun b _ hb => by simp [hb.symm])
    (by simp)]
  simpa using Fintype.sum_bijective r hr _ (fun j => m (r (σ h).2) j * Φ j) fun _ => rfl

/-- **[GE.CZ1.h10]** Action of the generator at a half-edge (on vertices). -/
theorem act_genL {A : Type} [Fintype A] {e : Model.SM.Adj} {h : Fin Γ.g.nH}
    {r : evColor (Γ.g.field h) → A} {m : A → A → ℂ} (hg : IsGen e _ r m) {F : Assign Γ → ℂ}
    {σ : Assign Γ} (Φ : A → ℂ) (hF : ∀ x, F (Function.update σ h x) = Φ (r x.2)) :
    act h (genL e h) F σ = ∑ j, m (r (σ h).2) j * Φ j :=
  act_spinDiag hg.1 m (fun x y => by rw [genL, hg.2]) Φ hF

/-- **[GE.CZ1.h11] Adjoint Casimir** of the generators at a gluon half-edge. -/
theorem genL_casimir {h : Fin Γ.g.nH} (hf : Γ.g.field h = .gluon) (x z : HIdx Γ h) :
    ∑ e, ∑ y, genL e h y x * genL e h z y = if x = z then 3 else 0 := by
  have hr := (isGen_gluon hf 0).1
  have h1 : ∀ e, ∑ y, genL e h y x * genL e h z y = if x.1 = z.1 then
      ∑ c, SU3.su3.structConst (adjOf _ x.2) c e * SU3.su3.structConst (adjOf _ z.2) c e
      else 0 := by
    intro e
    rw [Fintype.sum_prod_type, Finset.sum_eq_single x.1 (fun b _ hb => by simp [genL, hb])
      (by simp)]
    by_cases hs : x.1 = z.1
    · simp only [genL, hs, ite_true, (isGen_gluon hf e).2]
      refine Fintype.sum_bijective _ hr _ _ fun c => ?_
      rw [structConst_swap_right e (adjOf _ x.2), SU3.su3.structConst_cyclic e (adjOf _ x.2),
        SU3.su3.structConst_cyclic e (adjOf _ z.2)]
      linear_combination (-(SU3.su3.structConst (adjOf _ x.2) (adjOf _ c) e *
        SU3.su3.structConst (adjOf _ z.2) (adjOf _ c) e)) * I_sq
    · simp [genL, hs, Ne.symm hs]
  simp only [h1]
  by_cases hs : x.1 = z.1
  · simp only [hs, ite_true]
    rw [Finset.sum_comm, SU3.casimir_adjoint]
    simp only [hr.1.eq_iff, Prod.ext_iff, hs, true_and]
  · simp [hs, Prod.ext_iff]

/-! ### Vertices and lines of a graph -/

/-- **[GE.CZ1.h12]** The half-edges of species `f` at `v` (the list behind `findField`). -/
def fieldList (v : Fin Γ.g.nV) (f : FieldKind nf) : List (Fin Γ.g.nH) :=
  (hList Γ v).filter fun h => Γ.g.field h = f

/-- **[GE.CZ1.h12]** Members of `fieldList`. -/
theorem mem_fieldList {v : Fin Γ.g.nV} {f : FieldKind nf} {h : Fin Γ.g.nH} :
    h ∈ fieldList v f ↔ Γ.g.vtx h = v ∧ Γ.g.field h = f := by
  simp [fieldList, hList, and_comm]

/-- **[GE.CZ1.h12]** The species at a well-formed vertex other than an operator. -/
theorem map_field_eq (hwf : Γ.g.WellFormed) {v : Fin Γ.g.nV} {sig : Multiset (FieldKind nf)}
    (hsig : (Γ.g.kind v).signature = some sig) (hop : ∀ a, Γ.g.kind v ≠ .pdfOp a) :
    (Γ.g.halfEdgesAt v).val.map Γ.g.field = sig :=
  (hwf.signature v sig hsig).resolve_right fun ⟨a, ha, _⟩ => hop a ha

/-- **[GE.CZ1.h12]** The number of half-edges of a species is its multiplicity. -/
theorem fieldList_length {v : Fin Γ.g.nV} {sig : Multiset (FieldKind nf)}
    (hm : (Γ.g.halfEdgesAt v).val.map Γ.g.field = sig) (f : FieldKind nf) :
    (fieldList v f).length = sig.count f := by
  have hl : (Γ.g.halfEdgesAt v).val = (hList Γ v : Multiset (Fin Γ.g.nH)) := rfl
  rw [← hm, Multiset.count_map, hl, Multiset.filter_coe, Multiset.coe_card]
  simp only [fieldList, eq_comm]

/-- **[GE.CZ1.h12]** A species of multiplicity one has a single half-edge. -/
theorem fieldList_single {v : Fin Γ.g.nV} {sig : Multiset (FieldKind nf)}
    (hm : (Γ.g.halfEdgesAt v).val.map Γ.g.field = sig) {f : FieldKind nf} (hc : sig.count f = 1) :
    ∃ a, fieldList v f = [a] ∧ Γ.g.field a = f := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 ((fieldList_length hm f).trans hc)
  exact ⟨a, ha, (mem_fieldList.1 (ha ▸ List.mem_singleton_self a)).2⟩

/-- **[GE.CZ1.h12]** A sum over the half-edges at a vertex, species by species. -/
theorem sum_vertex {v : Fin Γ.g.nV} {sig : Multiset (FieldKind nf)}
    (hm : (Γ.g.halfEdgesAt v).val.map Γ.g.field = sig) (G : Fin Γ.g.nH → ℂ) :
    ∑ h ∈ Finset.univ.filter (fun h => Γ.g.vtx h = v), G h =
      ∑ f ∈ sig.toFinset, ((fieldList v f).map G).sum := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := Γ.g.field) (t := sig.toFinset)]
  · refine Finset.sum_congr rfl fun f _ => ?_
    have hn : (fieldList v f).Nodup := ((List.nodup_finRange _).filter _).filter _
    rw [← List.sum_toFinset G hn]
    exact Finset.sum_congr (Finset.ext fun h => by simp [mem_fieldList]) fun _ _ => rfl
  · exact fun h hh => Multiset.mem_toFinset.2 (hm ▸ Multiset.mem_map_of_mem _ hh)

/-- **[GE.CZ1.h13] Locality of the vertex colour factor**: it reads only the labels at its
vertex. -/
theorem vertexColorFactor_congr (t : Term Γ) {σ σ' : Assign Γ} {v : Fin Γ.g.nV}
    (hσ : ∀ k, Γ.g.vtx k = v → σ' k = σ k) :
    vertexColorFactor t σ' v = vertexColorFactor t σ v := by
  have hs : ∀ l i k, slotHE Γ v l i = some k → σ' k = σ k := fun l i k hk =>
    hσ k (slotHE_spec hk).1
  have hf : ∀ f n k, findField Γ v f n = some k → σ' k = σ k := fun f n k hk =>
    hσ k (mem_fieldList.1 (List.mem_of_getElem? hk)).1
  unfold vertexColorFactor
  dsimp only
  split_ifs
  · rfl
  · rcases he : findField Γ v .eikonal 0 with _ | e <;>
      rcases hp : ((hList Γ v).filter fun h => Γ.g.field h != .eikonal)[0]? with _ | p <;> try rfl
    have hpv := List.mem_of_getElem? hp
    simp only [hList, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hpv
    dsimp only
    rw [hf _ _ e he, hσ p hpv.1]
  · rcases h1 : findField Γ v .eikonal 0 with _ | e1 <;>
      rcases h2 : findField Γ v .eikonal 1 with _ | e2 <;>
      rcases h3 : findField Γ v .gluon 0 with _ | g <;> try rfl
    have hsl : ∀ k, k = e1 ∨ k = e2 → σ' k = σ k := by
      rintro k (rfl | rfl)
      exacts [hf _ _ _ h1, hf _ _ _ h2]
    dsimp only [eikonalVertexColor]
    rw [hf _ _ g h3, hsl (eikonalColorSlots e1 e2).1, hsl (eikonalColorSlots e1 e2).2] <;>
      (unfold eikonalColorSlots; dsimp only; split_ifs <;> simp)
  · cases Model.SM.slotKinds (Γ.g.kind v) with
    | none => rfl
    | some l =>
      have ha : (fun i => match slotHE Γ v l i with
          | some h => adjOf (Γ.g.field h) (σ' h).2
          | none => (0 : Model.SM.Adj)) = fun i => match slotHE Γ v l i with
          | some h => adjOf (Γ.g.field h) (σ h).2
          | none => 0 := by
        funext i
        rcases h : slotHE Γ v l i with _ | k <;> [rfl; simp only [hs l i k h]]
      dsimp only
      generalize Model.SM.lineRule (V := Fin 4 → ℂ) ⟨nf, t.kin.charge, t.kin.gaugeParam⟩
        (4 * Real.pi) 1 0 (Γ.side v) (Γ.g.kind v) (fun _ => 0) (fun _ => 0) 0 = L
      rcases L with _ | ⟨_, colF⟩
      · cases Model.SM.bosonColor (Γ.g.kind v) <;> cases slotHE Γ v l 1 <;>
          cases slotHE Γ v l 0 <;> first | rfl | exact congrArg _ ha
      · rcases h1 : slotHE Γ v l 1 with _ | k1 <;> rcases h0 : slotHE Γ v l 0 with _ | k0 <;>
          try rfl
        change colF _ _ _ = colF _ _ _
        exact congr (congr (congrArg colF ha) (by rw [hs l 1 k1 h1])) (by rw [hs l 0 k0 h0])

/-- **[GE.CZ1.h14] Invariance of the vertices**: the generators at all half-edges of a `qqg`,
`current` or `ggg` vertex annihilate its colour factor. -/
theorem vertexColorFactor_inv (hwf : Γ.g.WellFormed) (t : Term Γ) (v : Fin Γ.g.nV)
    (hk : (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ggg ∨ ∃ f, Γ.g.kind v = .current f)
    (e : Model.SM.Adj) (σ : Assign Γ) :
    ∑ h ∈ Finset.univ.filter (fun h => Γ.g.vtx h = v),
      act h (genL e h) (fun σ => vertexColorFactor t σ v) σ = 0 := by
  have hfind : ∀ f n, findField Γ v f n = (fieldList v f)[n]? := fun _ _ => rfl
  rcases hk with ⟨f, hk⟩ | hk | ⟨f, hk⟩
  · have hm := map_field_eq hwf (v := v) (by rw [hk]; rfl) (by simp [hk])
    obtain ⟨a, ha, hfa⟩ := fieldList_single hm (f := .quark f) (by simp)
    obtain ⟨b, hb, hfb⟩ := fieldList_single hm (f := .antiquark f) (by simp)
    obtain ⟨c, hc, hfc⟩ := fieldList_single hm (f := .gluon) (by simp)
    have hab : a ≠ b := by rintro rfl; rw [hfa] at hfb; cases hfb
    have hac : a ≠ c := by rintro rfl; rw [hfa] at hfc; cases hfc
    have hbc : b ≠ c := by rintro rfl; rw [hfb] at hfc; cases hfc
    have hV : ∀ σ : Assign Γ, vertexColorFactor t σ v = SU3.su3.t (adjOf _ (σ c).2)
        (col3 _ (σ a).2) (col3 _ (σ b).2) := fun σ => by
      simp [vertexColorFactor, hk, isPdfOp, Model.SM.slotKinds, slotHE, slotField, hfind,
        Model.SM.lineRule, ha, hb, hc, Model.SM.V_74_color]
    have hS : ∀ G : Fin Γ.g.nH → ℂ, ∑ h ∈ Finset.univ.filter (fun h => Γ.g.vtx h = v), G h =
        G a + G b + G c := fun G => by simp [sum_vertex hm, ha, hb, hc, add_assoc]
    rw [hS, act_genL (isGen_quark hfa e) (fun j => SU3.su3.t (adjOf _ (σ c).2) j (col3 _ (σ b).2))
        (fun x => by simp [hV, hab.symm, hac.symm]),
      act_genL (isGen_antiquark hfb e) (fun j => SU3.su3.t (adjOf _ (σ c).2) (col3 _ (σ a).2) j)
        (fun x => by simp [hV, hab, hbc.symm]),
      act_genL (isGen_gluon hfc e) (fun j => SU3.su3.t j (col3 _ (σ a).2) (col3 _ (σ b).2))
        (fun x => by simp [hV, hac, hbc])]
    exact gen_vertex_inv e _ _ _
  · have hm := map_field_eq hwf (v := v) (by rw [hk]; rfl) (by simp [hk])
    obtain ⟨a, b, c, hl⟩ := List.length_eq_three.1 ((fieldList_length hm .gluon).trans (by simp))
    have hF : ∀ h ∈ [a, b, c], Γ.g.field h = .gluon := fun h hh => (mem_fieldList.1 (hl ▸ hh)).2
    have hnd : [a, b, c].Nodup := hl ▸ ((List.nodup_finRange _).filter _).filter _
    obtain ⟨⟨hab, hac⟩, hbc⟩ : (a ≠ b ∧ a ≠ c) ∧ b ≠ c := by simpa using hnd
    have hV : ∀ σ : Assign Γ, vertexColorFactor t σ v = SU3.su3.structConst (adjOf _ (σ a).2)
        (adjOf _ (σ b).2) (adjOf _ (σ c).2) := fun σ => by
      simp [vertexColorFactor, hk, isPdfOp, Model.SM.slotKinds, slotHE, slotField, hfind,
        Model.SM.lineRule, Model.SM.bosonColor, hl]
    have hS : ∀ G : Fin Γ.g.nH → ℂ, ∑ h ∈ Finset.univ.filter (fun h => Γ.g.vtx h = v), G h =
        G a + G b + G c := fun G => by simp [sum_vertex hm, hl, add_assoc]
    rw [hS, act_genL (isGen_gluon (hF a (by simp)) e)
        (fun j => SU3.su3.structConst j (adjOf _ (σ b).2) (adjOf _ (σ c).2))
        (fun x => by simp [hV, Ne.symm hab, Ne.symm hac]),
      act_genL (isGen_gluon (hF b (by simp)) e)
        (fun j => SU3.su3.structConst (adjOf _ (σ a).2) j (adjOf _ (σ c).2))
        (fun x => by simp [hV, hab, Ne.symm hbc]),
      act_genL (isGen_gluon (hF c (by simp)) e)
        (fun j => SU3.su3.structConst (adjOf _ (σ a).2) (adjOf _ (σ b).2) j)
        (fun x => by simp [hV, hac, hbc])]
    exact structConst_jacobi e _ _ _
  · have hm := map_field_eq hwf (v := v) (by rw [hk]; rfl) (by simp [hk])
    obtain ⟨a, ha, hfa⟩ := fieldList_single hm (f := .quark f) (by simp)
    obtain ⟨b, hb, hfb⟩ := fieldList_single hm (f := .antiquark f) (by simp)
    have hab : a ≠ b := by rintro rfl; rw [hfa] at hfb; cases hfb
    have hV : ∀ σ : Assign Γ, vertexColorFactor t σ v =
        if col3 _ (σ a).2 = col3 _ (σ b).2 then 1 else 0 := fun σ => by
      simp [vertexColorFactor, hk, isPdfOp, Model.SM.slotKinds, slotHE, slotField, hfind,
        Model.SM.lineRule, ha, hb, Matrix.one_apply]
    have hS : ∀ G : Fin Γ.g.nH → ℂ, ∑ h ∈ Finset.univ.filter (fun h => Γ.g.vtx h = v), G h =
        G a + G b := fun G => by simp [sum_vertex hm, ha, hb]
    rw [hS, act_genL (isGen_quark hfa e) (fun j => if j = col3 _ (σ b).2 then 1 else 0)
        (fun x => by simp [hV, hab.symm]),
      act_genL (isGen_antiquark hfb e) (fun j => if col3 _ (σ a).2 = j then 1 else 0)
        (fun x => by simp [hV, hab])]
    simp

/-- **[GE.CZ1.h15] Invariance of a `δ`** between two half-edges in dual representations. -/
theorem delta_inv {A : Type} [Fintype A] [DecidableEq A] {e : Model.SM.Adj} {h k : Fin Γ.g.nH}
    (hne : k ≠ h) {r : evColor (Γ.g.field h) → A} {r' : evColor (Γ.g.field k) → A}
    {m m' : A → A → ℂ} (hg : IsGen e _ r m) (hg' : IsGen e _ r' m')
    (hm : ∀ a b, m' a b = -m b a) {F : Assign Γ → ℂ}
    (hF : ∀ σ, F σ = if r (σ h).2 = r' (σ k).2 then 1 else 0) (σ : Assign Γ) :
    act h (fun a b => genL e h b a) F σ + act k (fun a b => genL e k b a) F σ = 0 := by
  rw [act_spinDiag hg.1 (fun a b => m b a) (fun x y => by simp only [genL, hg.2, eq_comm])
      (fun j => if j = r' (σ k).2 then 1 else 0) (fun x => by simp [hF, hne]),
    act_spinDiag hg'.1 (fun a b => m' b a) (fun x y => by simp only [genL, hg'.2, eq_comm])
      (fun j => if r (σ h).2 = j then 1 else 0) (fun x => by simp [hF, hne.symm])]
  simp [hm]

/-- **[GE.CZ1.h15] Invariance of the lines**: the transposed generators at the two ends of a quark
or gluon line annihilate its colour `δ`. -/
theorem pairColorFactor_inv (hwf : Γ.g.WellFormed) (h : Fin Γ.g.nH)
    (hf : (∃ q, Γ.g.field h = .quark q) ∨ (∃ q, Γ.g.field h = .antiquark q) ∨
      Γ.g.field h = .gluon) (e : Model.SM.Adj) (σ : Assign Γ) :
    act h (fun a b => genL e h b a) (fun σ => pairColorFactor σ h) σ +
      act (Γ.g.pair h) (fun a b => genL e (Γ.g.pair h) b a) (fun σ => pairColorFactor σ h) σ
      = 0 := by
  have hd := hwf.dual h
  rcases hf with ⟨q, hf⟩ | ⟨q, hf⟩ | hf <;> rw [hf] at hd
  · exact delta_inv (hwf.no_external h) (isGen_quark hf e) (isGen_antiquark hd e)
      (fun _ _ => rfl) (fun σ => by unfold pairColorFactor; split <;> simp_all) σ
  · exact delta_inv (hwf.no_external h) (isGen_antiquark hf e) (isGen_quark hd e)
      (fun _ _ => (neg_neg _).symm) (fun σ => by unfold pairColorFactor; split <;> simp_all) σ
  · exact delta_inv (hwf.no_external h) (isGen_gluon hf e) (isGen_gluon hd e)
      (fun a b => by rw [structConst_swap_right e b a]; ring)
      (fun σ => by unfold pairColorFactor; split <;> simp_all) σ

/-- **[GE.CZ1.h16]** The line factor reads only the labels at its two ends. -/
theorem pairColorFactor_indep {h k : Fin Γ.g.nH} (h1 : k ≠ h) (h2 : k ≠ Γ.g.pair h) :
    Indep (L := HIdx Γ) k (fun σ => pairColorFactor σ h) := by
  intro σ x
  simp only [pairColorFactor, Function.update_of_ne h1.symm, Function.update_of_ne h2.symm]

/-- **[GE.CZ1.h17] Vanishing for a blob of `qqg`, `ggg` and `current` vertices** joined to the
rest by the gluon line `h0` only ([GE.CZ1] without ghost and four-gluon vertices). -/
theorem colorFactorD_sum_eq_zero_of_blob (t : Term Γ) (hwf : Γ.g.WellFormed)
    (S : Finset (Fin Γ.g.nV)) (h0 : Fin Γ.g.nH) (hv0 : Γ.g.vtx h0 ∈ S)
    (hp0 : Γ.g.vtx (Γ.g.pair h0) ∉ S) (hf0 : Γ.g.field h0 = .gluon)
    (hout : ∀ h, Γ.g.vtx h ∈ S → Γ.g.vtx (Γ.g.pair h) ∉ S → h = h0)
    (hk : ∀ v ∈ S, (∃ f, Γ.g.kind v = .qqg f) ∨ Γ.g.kind v = .ggg ∨
      ∃ f, Γ.g.kind v = .current f) :
    ∑ σ : Assign Γ, colorFactorD t σ = 0 := by
  classical
  let T0 := Finset.univ.filter fun h : Fin Γ.g.nH => Γ.g.vtx h ∈ S ∧ h ≠ h0
  let J := Finset.univ.filter fun h : Fin Γ.g.nH => h < Γ.g.pair h
  let J1 := J.filter fun h => Γ.g.vtx h ∈ S ∧ Γ.g.vtx (Γ.g.pair h) ∈ S
  let J2 := J.filter fun h => ¬(Γ.g.vtx h ∈ S ∧ Γ.g.vtx (Γ.g.pair h) ∈ S)
  have hinv := Γ.g.pair_invol
  have hT0 : ∀ h, h ∈ T0 ↔ Γ.g.vtx h ∈ S ∧ h ≠ h0 := fun h => by simp [T0]
  have hJ1 : ∀ h, h ∈ J1 ↔ h < Γ.g.pair h ∧ Γ.g.vtx h ∈ S ∧ Γ.g.vtx (Γ.g.pair h) ∈ S :=
    fun h => by simp [J1, J]
  have hin : ∀ h ∈ T0, Γ.g.vtx (Γ.g.pair h) ∈ S := fun h hh => by
    by_contra hc
    exact ((hT0 h).1 hh).2 (hout h ((hT0 h).1 hh).1 hc)
  have hfield : ∀ h, Γ.g.vtx h ∈ S → (∃ q, Γ.g.field h = .quark q) ∨
      (∃ q, Γ.g.field h = .antiquark q) ∨ Γ.g.field h = .gluon := by
    intro h hh
    rcases hk _ hh with ⟨f, e⟩ | e | ⟨f, e⟩ <;>
    · have := map_field_eq hwf (by rw [e]; rfl) (by simp [e]) ▸
        Multiset.mem_map_of_mem Γ.g.field (s := (Γ.g.halfEdgesAt (Γ.g.vtx h)).val)
          (by simp [FGraph.halfEdgesAt] : h ∈ _)
      simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at this
      aesop
  have hvind : ∀ h v, Γ.g.vtx h ≠ v →
      Indep (L := HIdx Γ) h (fun σ => vertexColorFactor t σ v) := fun h v hne σ x =>
    vertexColorFactor_congr t fun k hkv => Function.update_of_ne (by rintro rfl; exact hne hkv) _ _
  have hsplit : ∀ σ : Assign Γ, colorFactorD t σ = (∏ v ∈ S, vertexColorFactor t σ v) *
      (∏ h ∈ J1, pairColorFactor σ h) *
      ((∏ v ∈ Sᶜ, vertexColorFactor t σ v) * ∏ h ∈ J2, pairColorFactor σ h) := fun σ => by
    rw [colorFactorD_eq_prod, ← Finset.prod_mul_prod_compl S,
      ← Finset.prod_filter_mul_prod_filter_not J
        (fun h => Γ.g.vtx h ∈ S ∧ Γ.g.vtx (Γ.g.pair h) ∈ S)]
    ring
  simp only [hsplit]
  refine network_sum_eq_zero (L := HIdx Γ) h0 T0 (by simp [T0]) (fun e h => genL e h)
    (fun σ => ∏ v ∈ S, vertexColorFactor t σ v) (fun σ => ∏ h ∈ J1, pairColorFactor σ h)
    (fun σ => (∏ v ∈ Sᶜ, vertexColorFactor t σ v) * ∏ h ∈ J2, pairColorFactor σ h)
    ?_ ?_ ?_ ?_ (c := 3) (by norm_num) (genL_casimir hf0)
  · intro e σ
    have hmem : ∀ h, h ∈ insert h0 T0 ↔ Γ.g.vtx h ∈ S := fun h => by
      by_cases hh : h = h0 <;> simp [hT0, hh, hv0]
    refine sum_act_prod (L := HIdx Γ) _ S Γ.g.vtx (fun v σ => vertexColorFactor t σ v)
      (fun h => genL e h) (fun h hh => (hmem h).1 hh) (fun h _ v _ hne => hvind h v hne)
      (fun v hv σ => ?_) σ
    rw [← vertexColorFactor_inv hwf t v (hk v hv) e σ]
    refine Finset.sum_congr (Finset.ext fun h => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, hmem, Finset.mem_univ, true_and, and_iff_right_iff_imp]
    exact fun he => he ▸ hv
  · intro e σ
    refine sum_act_prod (L := HIdx Γ) T0 J1 (fun h => min h (Γ.g.pair h))
      (fun h σ => pairColorFactor σ h) (fun h a b => genL e h b a) (fun h hh => ?_)
      (fun h hh j hj hne => ?_) (fun j hj σ => ?_) σ
    · rcases lt_or_gt_of_ne (hwf.no_external h) with hl | hl
      · rw [min_eq_right hl.le, hJ1, hinv]
        exact ⟨hl, hin h hh, ((hT0 h).1 hh).1⟩
      · rw [min_eq_left hl.le, hJ1]
        exact ⟨hl, ((hT0 h).1 hh).1, hin h hh⟩
    · have hl := ((hJ1 j).1 hj).1
      refine pairColorFactor_indep (fun he => hne ?_) (fun he => hne ?_)
      · rw [he, min_eq_left hl.le]
      · rw [he, hinv, min_eq_right hl.le]
    · obtain ⟨hl, h1, h2⟩ := (hJ1 j).1 hj
      have hS : T0.filter (fun h => min h (Γ.g.pair h) = j) = {j, Γ.g.pair j} := by
        ext h
        simp only [Finset.mem_filter, hT0, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hm⟩
          rcases min_choice h (Γ.g.pair h) with hc | hc
          · exact .inl (hc.symm.trans hm)
          · exact .inr (by rw [← hm, hc, hinv])
        · rintro (rfl | rfl)
          · exact ⟨⟨h1, by rintro rfl; exact hp0 h2⟩, min_eq_left hl.le⟩
          · exact ⟨⟨h2, by rintro he; exact hp0 (by rw [← he, hinv]; exact h1)⟩,
              by rw [hinv, min_eq_right hl.le]⟩
      rw [hS, Finset.sum_pair hl.ne]
      exact pairColorFactor_inv hwf j (hfield j h1) e σ
  · intro σ x
    refine Finset.prod_congr rfl fun j hj => ?_
    obtain ⟨_, h1, h2⟩ := (hJ1 j).1 hj
    exact pairColorFactor_indep (by rintro rfl; exact hp0 h2)
      (by rintro rfl; exact hp0 (by rw [hinv]; exact h1)) σ x
  · intro h hh σ x
    refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun v hv => ?_)
      (Finset.prod_congr rfl fun j hj => ?_)
    · exact hvind h v (by rintro rfl; exact Finset.mem_compl.1 hv ((hT0 h).1 hh).1) σ x
    · have hj' := (Finset.mem_filter.1 hj).2
      refine pairColorFactor_indep (fun he => hj' ?_) (fun he => hj' ?_) σ x
      · subst he; exact ⟨((hT0 _).1 hh).1, hin _ hh⟩
      · subst he
        exact ⟨by simpa only [hinv] using hin _ hh, ((hT0 _).1 hh).1⟩

end GE

end DISFact
