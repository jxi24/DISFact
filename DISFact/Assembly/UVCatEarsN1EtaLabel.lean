import DISFact.Assembly.UVCatEarsN1EtaForm
import DISFact.Assembly.UVCatEarsN1TargetRouting

/-!
# [R.15a.3.E.h2y25] N1c-η: the vertex chain on every labelling of the N1 skeletons

The closed form [R.15a.3.E.h2y23h] of the vertex chain on every labelling of `catEarsVertexLeftFG` and
`catEarsVertexRightFG`, and the coefficients `±1` of the virtual loop on its three lines.
-/

namespace DISFact.CtGraphs

open DISFact.GE

variable {nf : ℕ}

/-- **[R.15a.3.E.h2y25a]** The vertex chain on a labelling, from the facts on the skeleton: the gluon
line enters through its smaller end `g'`. -/
theorem chainMatMD_vertex_relabel {Γ : CutGraph nf} {σV : Equiv.Perm (Fin Γ.g.nV)}
    {σH : Equiv.Perm (Fin Γ.g.nH)} {g h0 a b c : Fin Γ.g.nH} (hG : OneGluon Γ g)
    (hu : ∀ v, Γ.g.kind v ≠ .target → ∀ f',
      ((hList Γ v).filter fun h => Γ.g.field h = f').length ≤ 1)
    (hC : ChainOK Γ g [h0, a, b, c]) {f₁ f₂ f₃ : Fin nf}
    (ka : Γ.g.kind (Γ.g.vtx a) = .qqg f₁) (kb : Γ.g.kind (Γ.g.vtx b) = .current f₂)
    (kc : Γ.g.kind (Γ.g.vtx c) = .qqg f₃) (va : Γ.g.vtx a = Γ.g.vtx g)
    (vc : Γ.g.vtx c = Γ.g.vtx (Γ.g.pair g))
    (t0 : Γ.g.kind (Γ.g.vtx h0) = .target) (tc : Γ.g.kind (Γ.g.vtx (Γ.g.pair c)) = .target)
    (pa : Γ.g.kind (Γ.g.vtx (Γ.g.pair a)) ≠ .target)
    (pb : Γ.g.kind (Γ.g.vtx (Γ.g.pair b)) ≠ .target)
    (hcut : ∀ h, Canon.isCut (Γ.relabel σV σH) h = false)
    (k : Kin nf) (hξ : k.gaugeParam = 1) (R : MomentumRouting (Γ.relabel σV σH))
    (μT : Fin (Γ.relabel σV σH).g.nH → Fin 4) (pm : PhotonMode) (ρ : Option (Fin 4))
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    ∃ g', (g' = σH g ∨ g' = σH (Γ.g.pair g)) ∧
      ∀ H : HardSplit (Γ.relabel σV σH), H.extra = true → ∀ η : ℝ,
      chainMatMD (Term.base k R) H η 4 pm [σH h0, σH a, σH b, σH c] μT ρ =
        (vertexConst (Γ := Γ.relabel σV σH) k (σH a) (σH b) (σH c) g' f₂ /
          (lineDen k R H η (σH a) * lineDen k R H η (σH b) * lineDen k R H η g')) •
        vertexNum (DiracModel4.γ (cvec ((Term.base k R).propMom (σH a) H.loops))) (DiracModel4.γ (chainPhotonVec k ρ))
          (DiracModel4.γ (cvec ((Term.base k R).propMom (σH b) H.loops))) := by
  have hv : ∀ h, (Γ.relabel σV σH).g.vtx (σH h) = σV (Γ.g.vtx h) := fun h => by
    simp [CutGraph.relabel]
  have hk : ∀ h, (Γ.relabel σV σH).g.kind ((Γ.relabel σV σH).g.vtx (σH h)) =
      Γ.g.kind (Γ.g.vtx h) := fun h => by simp [CutGraph.relabel]
  have hp : ∀ h, (Γ.relabel σV σH).g.pair (σH h) = σH (Γ.g.pair h) := fun h => by
    simp [CutGraph.relabel]
  have hG' : OneGluon (Γ.relabel σV σH) (σH g) := hG.relabel
  have hC' : ChainOK (Γ.relabel σV σH) (σH g) [σH h0, σH a, σH b, σH c] := hC.relabel hu
  have fnd : ∀ h f', Γ.g.kind (Γ.g.vtx h) = .qqg f' → σH h ∈ [σH a, σH b, σH c] →
      ∃ e, findField (Γ.relabel σV σH) ((Γ.relabel σV σH).g.vtx (σH h)) .gluon 0 = some e ∧
        (e = σH g ∨ e = (Γ.relabel σV σH).g.pair (σH g)) := fun h f' e hm => by
    rcases hC'.vert (σH h) hm with ⟨f'', h1⟩ | ⟨-, h1 | h1⟩
    · rw [hk, e] at h1; cases h1
    · exact ⟨_, h1, .inl rfl⟩
    · exact ⟨_, h1, .inr rfl⟩
  obtain ⟨ea, fa, ha⟩ := fnd a _ ka (by simp)
  obtain ⟨ec, fc, hc⟩ := fnd c _ kc (by simp)
  have main : ∀ g', OneGluon (Γ.relabel σV σH) g' → g' < (Γ.relabel σV σH).g.pair g' →
      (ea = g' ∨ ea = (Γ.relabel σV σH).g.pair g') → (ec = g' ∨ ec = (Γ.relabel σV σH).g.pair g') →
      ((Γ.relabel σV σH).g.vtx (σH a) = (Γ.relabel σV σH).g.vtx g' ∨
        (Γ.relabel σV σH).g.vtx (σH c) = (Γ.relabel σV σH).g.vtx g') →
      ∀ H : HardSplit (Γ.relabel σV σH), H.extra = true → ∀ η : ℝ,
      chainMatMD (Term.base k R) H η 4 pm [σH h0, σH a, σH b, σH c] μT ρ =
        (vertexConst (Γ := Γ.relabel σV σH) k (σH a) (σH b) (σH c) g' f₂ /
          (lineDen k R H η (σH a) * lineDen k R H η (σH b) * lineDen k R H η g')) •
        vertexNum (DiracModel4.γ (cvec ((Term.base k R).propMom (σH a) H.loops))) (DiracModel4.γ (chainPhotonVec k ρ))
          (DiracModel4.γ (cvec ((Term.base k R).propMom (σH b) H.loops))) :=
    fun g' h1 h2 h3 h4 h5 H hx η => chainMatMD_vertex_four h1 h2 k hξ R H hx η ((hk a).trans ka)
      ((hk b).trans kb) ((hk c).trans kc) fa h3 fc h4 h5 ((hk h0).trans t0)
      (by rw [hp, hk]; exact tc) (by rw [hp, hk]; exact pa) (by rw [hp, hk]; exact pb)
      (hcut _) (hcut _) (hcut _) μT pm ρ hρ
  rcases lt_or_ge (σH g) ((Γ.relabel σV σH).g.pair (σH g)) with hlt | hge
  · exact ⟨σH g, .inl rfl, main _ hG' hlt ha hc (.inl (by rw [hv, hv, va]))⟩
  · have pi : (Γ.relabel σV σH).g.pair ((Γ.relabel σV σH).g.pair (σH g)) = σH g :=
      (Γ.relabel σV σH).g.pair_invol _
    refine ⟨(Γ.relabel σV σH).g.pair (σH g), .inr (hp g), main _ hG'.symm
      (lt_of_lt_of_eq (lt_of_le_of_ne hge hG'.ne) pi.symm) (ha.symm.imp id (·.trans pi.symm))
      (hc.symm.imp id (·.trans pi.symm)) (.inr ?_)⟩
    rw [hp, hv, hv, vc]

/-- **[R.15a.3.E.h2y25b]** An integer that divides one squares to one. -/
theorem sq_eq_one_of_mul {z c : ℤ} (h : 1 = z * c) : (c : ℝ) * c = 1 := by
  rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one_right z h.symm) with rfl | rfl <;> norm_num

/-- **[R.15a.3.E.h2y25c]** On `catEarsVertexLeftFG` the virtual loop runs through the lines `8`, `4`,
`10` with coefficients `±1`. -/
theorem n1L_loopCoeff_sq (f g : Fin nf) (R : MomentumRouting (catEarsVertexLeftFG f g))
    (u : Fin (catEarsVertexLeftFG f g).g.loops) (h0 : R.loopCoeff 0 u = 0)
    (h2 : R.loopCoeff 2 u = 0) :
    (R.loopCoeff 8 u : ℝ) * R.loopCoeff 8 u = 1 ∧ (R.loopCoeff 4 u : ℝ) * R.loopCoeff 4 u = 1 ∧
      (R.loopCoeff 10 u : ℝ) * R.loopCoeff 10 u = 1 ∧
      (R.loopCoeff 13 u : ℝ) * R.loopCoeff 13 u = 1 := by
  obtain ⟨h1, -, -, hall⟩ := n1L_legRouting f g R
  obtain ⟨x, y, z, e⟩ := hall (R.coord u)
  have e1 := e u
  rw [R.coord_loop, h0, h2] at e1
  simp only [Pi.single_eq_same, mul_zero, zero_add] at e1
  have h10 := sq_eq_one_of_mul e1
  have P : ∀ h, R.loopCoeff ((catEarsVertexLeftFG f g).g.pair h) u = -R.loopCoeff h u :=
    fun h => by rw [R.pair_loop h]; rfl
  have C : ∀ v, ∑ h ∈ (catEarsVertexLeftFG f g).g.halfEdgesAt v, R.loopCoeff h u = 0 :=
    fun v => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have p0 := P 0; have p1 := P 1; have p4 := P 4; have p10 := P 10
  have h1u := congrFun h1 u
  have c3 := C 3; have c4 := C 4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p4 p10 c3 c4 h1u
  have e8 : R.loopCoeff 8 u = -R.loopCoeff 10 u := by omega
  have e4 : R.loopCoeff 4 u = -R.loopCoeff 10 u := by omega
  have e13 : R.loopCoeff 13 u = -R.loopCoeff 10 u := by omega
  rw [e8, e4, e13]
  push_cast
  refine ⟨?_, ?_, h10, ?_⟩ <;> linarith

/-- **[R.15a.3.E.h2y25c]** On `catEarsVertexRightFG` the virtual loop runs through the lines `8`, `6`,
`10` with coefficients `±1`. -/
theorem n1R_loopCoeff_sq (f g : Fin nf) (R : MomentumRouting (catEarsVertexRightFG f g))
    (u : Fin (catEarsVertexRightFG f g).g.loops) (h0 : R.loopCoeff 0 u = 0)
    (h2 : R.loopCoeff 2 u = 0) :
    (R.loopCoeff 8 u : ℝ) * R.loopCoeff 8 u = 1 ∧ (R.loopCoeff 6 u : ℝ) * R.loopCoeff 6 u = 1 ∧
      (R.loopCoeff 10 u : ℝ) * R.loopCoeff 10 u = 1 ∧
      (R.loopCoeff 13 u : ℝ) * R.loopCoeff 13 u = 1 := by
  obtain ⟨h1, h3, -, hall⟩ := n1R_legRouting f g R
  obtain ⟨x, y, z, e⟩ := hall (R.coord u)
  have e1 := e u
  rw [R.coord_loop, h0, h2] at e1
  simp only [Pi.single_eq_same, mul_zero, zero_add] at e1
  have h10 := sq_eq_one_of_mul e1
  have P : ∀ h, R.loopCoeff ((catEarsVertexRightFG f g).g.pair h) u = -R.loopCoeff h u :=
    fun h => by rw [R.pair_loop h]; rfl
  have C : ∀ v, ∑ h ∈ (catEarsVertexRightFG f g).g.halfEdgesAt v, R.loopCoeff h u = 0 :=
    fun v => by rw [← Finset.sum_apply, R.cons_loop v]; rfl
  have p0 := P 0; have p1 := P 1; have p3 := P 3; have p6 := P 6; have p9 := P 9; have p10 := P 10
  have h1u := congrFun h1 u
  have h3u := congrFun h3 u
  have c3 := C 3; have c4 := C 4
  simp [FGraph.halfEdgesAt, Finset.sum_filter, Fin.sum_univ_succ] at p0 p1 p3 p6 p9 p10 c3 c4 h1u h3u
  have e8 : R.loopCoeff 8 u = -R.loopCoeff 10 u := by omega
  have e4 : R.loopCoeff 6 u = -R.loopCoeff 10 u := by omega
  have e13 : R.loopCoeff 13 u = -R.loopCoeff 10 u := by omega
  rw [e8, e4, e13]
  push_cast
  refine ⟨?_, ?_, h10, ?_⟩ <;> linarith

/-- **[R.15a.3.E.h2y25e]** The three-line loop function of the vertex `V` between the lines `a`, `b`
joined by the gluon line `g`, on the side `S` of the cut ([R.15a.3.E.h2y24f]). -/
noncomputable def vertexLoop {Γ : CutGraph nf} (k : Kin nf) (R : MomentumRouting Γ) (ℓ : LoopMomenta Γ)
    (u : Fin Γ.g.loops) (v : EuclideanSpace ℝ (Fin 2)) (m : Fin Γ.g.loops → ℝ) (a b g : Fin Γ.g.nH)
    (S : Bool) (V : Matrix (Fin 4) (Fin 4) ℂ) (i j : Fin 4) (η : ℝ) : ℂ :=
  LF.loopFun
    (fun n => Chain.i0Sign S * (R.loopCoeff (![a, b, g] n) u * lineMinus R k.q ℓ (![a, b, g] n)))
    (fun n => R.loopCoeff (![a, b, g] n) u * restPlus R k.q u m (![a, b, g] n))
    (fun n => Chain.i0Sign S * ‖linePerp R k.q ℓ u v (![a, b, g] n)‖ ^ 2)
    (vertexCoeff (DiracModel4.γ (cvec ⟨restPlus R k.q u m a, lineMinus R k.q ℓ a, linePerp R k.q ℓ u v a⟩))
      (((R.loopCoeff a u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) V
      (DiracModel4.γ (cvec ⟨restPlus R k.q u m b, lineMinus R k.q ℓ b, linePerp R k.q ℓ u v b⟩))
      (((R.loopCoeff b u : ℝ) : ℂ) • DiracModel4.γ (cvec ⟨1, 0, 0⟩)) i j) η (m u)

/-- **[R.15a.3.E.h2y25d]** No labelling of `catEarsVertexLeftFG` has a cut line. -/
theorem n1L_isCut (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (h : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.nH) :
    Canon.isCut ((catEarsVertexLeftFG f g).relabel σV σH) h = false := by
  obtain ⟨h', rfl⟩ := σH.surjective h
  have key : ∀ h : Fin 14, Canon.isCut (catEarsVertexLeftFG f g) h = false := fun h => by
    fin_cases h <;> simp [Canon.isCut]
  simpa [Canon.isCut, CutGraph.relabel] using key h'

/-- **[R.15a.3.E.h2y25e] The vertex chain `[0, 8, 4, 11]` of N1 in loop form**, on every labelling and routing
of `catEarsVertexLeftFG`, at `d = 4`, `ξ = 1`, `l_reg² = 0`: a constant times `loopFun` in `m_u`. -/
theorem n1L_chainMatMD_eq_loopFun (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexLeftFG f g).g.nH)) (k : Kin nf) (hξ : k.gaugeParam = 1)
    (R : MomentumRouting ((catEarsVertexLeftFG f g).relabel σV σH))
    (ℓ : LoopMomenta ((catEarsVertexLeftFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops) (h0 : R.loopCoeff (σH 0) u = 0)
    (h2 : R.loopCoeff (σH 2) u = 0) (μT : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.nH → Fin 4)
    (pm : PhotonMode) (ρ : Option (Fin 4))
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    ∃ g', (g' = σH 10 ∨ g' = σH 13) ∧ ∀ (v : EuclideanSpace ℝ (Fin 2))
      (m : Fin ((catEarsVertexLeftFG f g).relabel σV σH).g.loops → ℝ)
      (H : HardSplit ((catEarsVertexLeftFG f g).relabel σV σH)), H.extra = true →
      H.loops = plusLoops ℓ u v m → H.lsq = 0 → ∀ (η : ℝ) (i j : Fin 4),
      chainMatMD (Term.base k R) H η 4 pm ([0, 8, 4, 11].map σH) μT ρ i j =
        vertexConst (Γ := (catEarsVertexLeftFG f g).relabel σV σH) k (σH 8) (σH 4) (σH 11) g' f *
          (Chain.i0Sign true : ℂ) *
          vertexLoop k R ℓ u v m (σH 8) (σH 4) g' true (DiracModel4.γ (chainPhotonVec k ρ)) i j η := by
  obtain ⟨-, hu, hG⟩ := n1L_facts f g
  have hC := (n1L_chainOK f g [0, 8, 4, 11] (by simp)).2
  obtain ⟨c8, c4, c10, c13⟩ := n1L_loopCoeff_sq f g R.unrelabel u h0 h2
  have sd : ∀ h, ((catEarsVertexLeftFG f g).relabel σV σH).side (((catEarsVertexLeftFG f g).relabel σV σH).g.vtx (σH h)) =
      (catEarsVertexLeftFG f g).side ((catEarsVertexLeftFG f g).g.vtx h) := fun h => by simp [CutGraph.relabel]
  obtain ⟨g', hg', hM⟩ := chainMatMD_vertex_relabel (σV := σV) (σH := σH) hG hu hC
    (f₁ := f) (f₂ := f) (f₃ := f) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)
    (n1L_isCut f g σV σH) k hξ R μT pm ρ hρ
  refine ⟨g', hg', fun v m H hx hL hl η i j => ?_⟩
  refine (congrFun (congrFun (hM H hx η) i) j).trans ?_
  refine vertex_eq_loopFun k R ℓ u v m H hL hl η (σH 8) (σH 4) g' true (sd 8) (sd 4) ?_ c8 c4 ?_
    _ _ i j
  · rcases hg' with rfl | rfl
    · exact sd 10
    · exact sd 13
  · rcases hg' with rfl | rfl
    · exact c10
    · exact c13

/-- **[R.15a.3.E.h2y25d]** No labelling of `catEarsVertexRightFG` has a cut line. -/
theorem n1R_isCut (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (h : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.nH) :
    Canon.isCut ((catEarsVertexRightFG f g).relabel σV σH) h = false := by
  obtain ⟨h', rfl⟩ := σH.surjective h
  have key : ∀ h : Fin 14, Canon.isCut (catEarsVertexRightFG f g) h = false := fun h => by
    fin_cases h <;> simp [Canon.isCut]
  simpa [Canon.isCut, CutGraph.relabel] using key h'

/-- **[R.15a.3.E.h2y25e] The vertex chain `[2, 8, 6, 11]` of N1 in loop form**, on every labelling and routing
of `catEarsVertexRightFG`, at `d = 4`, `ξ = 1`, `l_reg² = 0`: a constant times `loopFun` in `m_u`. -/
theorem n1R_chainMatMD_eq_loopFun (f g : Fin nf) (σV : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nV))
    (σH : Equiv.Perm (Fin (catEarsVertexRightFG f g).g.nH)) (k : Kin nf) (hξ : k.gaugeParam = 1)
    (R : MomentumRouting ((catEarsVertexRightFG f g).relabel σV σH))
    (ℓ : LoopMomenta ((catEarsVertexRightFG f g).relabel σV σH))
    (u : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops) (h0 : R.loopCoeff (σH 0) u = 0)
    (h2 : R.loopCoeff (σH 2) u = 0) (μT : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.nH → Fin 4)
    (pm : PhotonMode) (ρ : Option (Fin 4))
    (hρ : (pm = .momenta ∧ ρ = none) ∨ (pm = .metric ∧ ρ.isSome = true)) :
    ∃ g', (g' = σH 10 ∨ g' = σH 13) ∧ ∀ (v : EuclideanSpace ℝ (Fin 2))
      (m : Fin ((catEarsVertexRightFG f g).relabel σV σH).g.loops → ℝ)
      (H : HardSplit ((catEarsVertexRightFG f g).relabel σV σH)), H.extra = true →
      H.loops = plusLoops ℓ u v m → H.lsq = 0 → ∀ (η : ℝ) (i j : Fin 4),
      chainMatMD (Term.base k R) H η 4 pm ([2, 8, 6, 11].map σH) μT ρ i j =
        vertexConst (Γ := (catEarsVertexRightFG f g).relabel σV σH) k (σH 8) (σH 6) (σH 11) g' f *
          (Chain.i0Sign false : ℂ) *
          vertexLoop k R ℓ u v m (σH 8) (σH 6) g' false (DiracModel4.γ (chainPhotonVec k ρ)) i j η := by
  obtain ⟨-, hu, hG⟩ := n1R_facts f g
  have hC := (n1R_chainOK f g [2, 8, 6, 11] (by simp)).2
  obtain ⟨c8, c4, c10, c13⟩ := n1R_loopCoeff_sq f g R.unrelabel u h0 h2
  have sd : ∀ h, ((catEarsVertexRightFG f g).relabel σV σH).side (((catEarsVertexRightFG f g).relabel σV σH).g.vtx (σH h)) =
      (catEarsVertexRightFG f g).side ((catEarsVertexRightFG f g).g.vtx h) := fun h => by simp [CutGraph.relabel]
  obtain ⟨g', hg', hM⟩ := chainMatMD_vertex_relabel (σV := σV) (σH := σH) hG hu hC
    (f₁ := f) (f₂ := f) (f₃ := f) rfl rfl rfl rfl rfl rfl rfl (by simp) (by simp)
    (n1R_isCut f g σV σH) k hξ R μT pm ρ hρ
  refine ⟨g', hg', fun v m H hx hL hl η i j => ?_⟩
  refine (congrFun (congrFun (hM H hx η) i) j).trans ?_
  refine vertex_eq_loopFun k R ℓ u v m H hL hl η (σH 8) (σH 6) g' false (sd 8) (sd 6) ?_ c8 c4 ?_
    _ _ i j
  · rcases hg' with rfl | rfl
    · exact sd 10
    · exact sd 13
  · rcases hg' with rfl | rfl
    · exact c10
    · exact c13

end DISFact.CtGraphs
