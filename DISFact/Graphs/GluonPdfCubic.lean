import DISFact.Graphs.GluonPdfChoices
import DISFact.Graphs.GluonPdfWilson

/-! # [G.38] Three-gluon slot permutations in a scalar Lorentz network -/

namespace DISFact.GE.GluonNet

variable {nf n : ℕ} {Γ : CutGraph nf}

open Classical in
/-- **[G.38]** Evaluate a scalar network in the absence of quark slots. -/
noncomputable def scalarNet (l : ℝ) (d : ℂ) (hs : List (Fin n)) (vs ls : List (Piece n)) :=
  if scalarOnly (vs ++ ls) then evaluation l d hs vs ls else none

/-- **[G.38]** Two alternatives with equal responses can replace one
another in the presence of any other scalar vertices and propagators. -/
noncomputable def response (l : ℝ) (d : ℂ) (hs : List (Fin n)) (p : Piece n)
    (vs ls : List (Piece n)) := scalarNet l d hs (p :: vs) ls

/-- **[G.38]** Absence of slots is preserved by the wiring relation. -/
theorem Wiring.scalar {e : Equiv.Perm (Fin n)} {xs ys : List (Piece n)}
    (h : Wiring e xs ys) : scalarOnly ys ↔ scalarOnly xs := by
  unfold scalarOnly
  constructor
  · intro hy x hx
    exact hy (e x.1,x.2) (h.ends.mem_iff.mpr (List.mem_map.mpr ⟨_,hx,rfl⟩))
  · intro hx y hy
    obtain ⟨x,hm,rfl⟩ := List.mem_map.mp (h.ends.mem_iff.mp hy)
    exact hx x hm

/-- **[G.38]** Relabelling a scalar network preserves its optional value. -/
theorem scalarNet_relabel (l : ℝ) (d : ℂ) (e : Equiv.Perm (Fin n))
    {hs ks : List (Fin n)} {vs ls ws ms : List (Piece n)}
    (h : ks.Perm (hs.map e)) (v : Wiring e vs ws) (p : Wiring e ls ms) :
    scalarNet l d ks ws ms = scalarNet l d hs vs ls := by
  unfold scalarNet
  rw [(v.append p).scalar,evaluation_relabel l d e h v p]

/-- **[G.38]** Reordering vertices gives identity wiring. -/
private theorem same {xs ys : List (Piece n)} (h : ys.Perm xs) :
    Wiring (Equiv.refl _) xs ys := by
  have eq : Piece.rename (Equiv.refl (Fin n)) = id := by
    funext p
    simp [Piece.rename]
  apply Wiring.of_perm
  simpa [eq] using h

/-- **[G.38]** Reordering scalar vertices leaves the network unchanged. -/
theorem scalarNet_perm (l : ℝ) (d : ℂ) (hs : List (Fin n))
    {vs ws : List (Piece n)} (p : vs.Perm ws) (ls : List (Piece n)) :
    scalarNet l d hs vs ls = scalarNet l d hs ws ls :=
  scalarNet_relabel l d (Equiv.refl _) (by simp) (same p) (same (.refl _))

/-- **[G.38]** The two sign changes cancel for a cubic alternative. -/
theorem response_sign (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (s : ℂ) (i j k : Fin n) (hk : k ∈ hs) (a b : GluonNetLine) :
    response l d hs (leg (-s) i j k (b ++ fsmul (-1) a)) =
      response l d hs (leg s i j k (a ++ fsmul (-1) b)) := by
  funext vs ls
  have hv (z : ℂ) (u : GluonNetLine) :
      scalarOnly ((leg z i j k u :: vs) ++ ls) ↔ scalarOnly (vs ++ ls) := by
    simp [scalarOnly,leg]
  unfold response scalarNet
  by_cases h : scalarOnly (vs ++ ls)
  · rw [ite_eq_left ((hv _ _).mpr h),ite_eq_left ((hv _ _).mpr h)]
    exact evaluation_leg_sign l d hs vs ls h s i j k hk a b
  · rw [ite_eq_right (mt (hv _ _).mp h),ite_eq_right (mt (hv _ _).mp h)]

/-- **[G.38]** Reversing just the metric leaves the same response. -/
theorem response_metric (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (s : ℂ) (i j k : Fin n) (a : GluonNetLine) :
    response l d hs (leg s i j k a) = response l d hs (leg s j i k a) := by
  have h : Wiring (Equiv.refl _) [leg s j i k a] [leg s i j k a] := by
    constructor
    · rfl
    · simp [leg,ports,List.Perm.swap]
    · simp [leg,links,List.perm_pair]
    · simp [leg]
  funext vs ls
  exact scalarNet_relabel l d (Equiv.refl _) (by simp)
    (h.append (same (.refl vs))) (same (.refl ls))


/-- **[G.38]** The three responses in the outgoing-slot convention,
including the colour tensor in each coefficient. -/
noncomputable def cubicResponses (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (u : Fin n → GluonNetLine) (col : Fin n → Model.SM.Adj) (γ : ℂ)
    (a b c : Fin n) : Multiset (List (Piece n) → List (Piece n) → Option ℂ) :=
  let s := SU3.su3.structConst (col a) (col b) (col c) * γ
  let w := fun i j k => response l d hs (leg s i j k (u i ++ fsmul (-1) (u j)))
  ↑[w a b c,w c a b,w b c a]

/-- **[G.38]** A cyclic rotation only reorders the three responses. -/
private theorem rotate (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (u : Fin n → GluonNetLine) (col : Fin n → Model.SM.Adj) (γ : ℂ)
    (a b c : Fin n) :
    cubicResponses l d hs u col γ a b c = cubicResponses l d hs u col γ b c a := by
  unfold cubicResponses
  rw [SU3.su3.structConst_cyclic (col a) (col b) (col c)]
  apply Multiset.coe_eq_coe.mpr
  exact (List.perm_middle (l₁ := [_,_]) (l₂ := []))

/-- **[G.38]** A transposition changes both the endpoint and the colour.
Their signs cancel in all three complete scalar contractions. -/
theorem transposeResponses (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (u : Fin n → GluonNetLine) (col : Fin n → Model.SM.Adj) (γ : ℂ)
    (a b c : Fin n) (ha : a ∈ hs) (hb : b ∈ hs) (hc : c ∈ hs) :
    cubicResponses l d hs u col γ b a c = cubicResponses l d hs u col γ a b c := by
  have rev (s : ℂ) (i j k : Fin n) (hk : k ∈ hs) :
      response l d hs (leg (-s) j i k (u j ++ fsmul (-1) (u i))) =
        response l d hs (leg s i j k (u i ++ fsmul (-1) (u j))) :=
    (response_metric ..).trans (response_sign _ _ _ _ _ _ _ hk _ _)
  unfold cubicResponses
  rw [SU3.su3.structConst_swap (col a) (col b) (col c),neg_mul]
  dsimp only
  rw [rev _ a b c hc,rev _ b c a ha,rev _ c a b hb]
  exact Multiset.coe_eq_coe.mpr ((List.Perm.swap _ _ []).cons _)

/-- **[G.38]** Generate the six orders by rotations and transpositions. -/
private theorem perm_three {A : Type} (hs : List (Fin n)) (F : Fin n → Fin n → Fin n → A)
    (rot : ∀ a b c, F a b c = F b c a)
    (sw : ∀ a b c, a ∈ hs → b ∈ hs → c ∈ hs → F b a c = F a b c)
    (a b c i j k : Fin n) (perm : [i,j,k].Perm [a,b,c]) (nd : [i,j,k].Nodup)
    (ha : a ∈ hs) (hb : b ∈ hs) (hc : c ∈ hs) : F i j k = F a b c := by
  have hi := perm.mem_iff.mp (show i ∈ [i,j,k] by simp)
  have hj := perm.mem_iff.mp (show j ∈ [i,j,k] by simp)
  have hk := perm.mem_iff.mp (show k ∈ [i,j,k] by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi hj hk
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  obtain ⟨⟨ij,ik⟩,jk,_⟩ := nd
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    rcases hk with rfl|rfl|rfl <;> first
      | contradiction
      | rfl
      | exact rot _ _ _
      | exact (rot _ _ _).symm
      | exact sw _ _ _ (by assumption) (by assumption) (by assumption)
      | exact (sw _ _ _ (by assumption) (by assumption) (by assumption)).trans (rot _ _ _)
      | exact (sw _ _ _ (by assumption) (by assumption) (by assumption)).trans (rot _ _ _).symm
/-- **[G.38]** Any slot order of a well-formed cubic vertex gives
the same multiset of colour-weighted network responses. -/
theorem responses_perm (l : ℝ) (d : ℂ) (hs : List (Fin n))
    (u : Fin n → GluonNetLine) (col : Fin n → Model.SM.Adj) (γ : ℂ)
    (a b c i j k : Fin n) (perm : [i,j,k].Perm [a,b,c]) (nd : [i,j,k].Nodup)
    (ha : a ∈ hs) (hb : b ∈ hs) (hc : c ∈ hs) :
    cubicResponses l d hs u col γ i j k = cubicResponses l d hs u col γ a b c := by
  exact perm_three hs _ (rotate l d hs u col γ) (transposeResponses l d hs u col γ)
    a b c i j k perm nd ha hb hc


/-- **[G.38]** Replace each chosen vertex in its actual context. -/
private theorem replace_each (l : ℝ) (d : ℂ) (hs : List (Fin n))
    {xs ys : List (Piece n)}
    (h : List.Forall₂ (fun a b => response l d hs a = response l d hs b) xs ys)
    (pre ls : List (Piece n)) :
    scalarNet l d hs (pre ++ xs) ls = scalarNet l d hs (pre ++ ys) ls := by
  induction h generalizing pre with
  | nil => rfl
  | @cons a b xs ys eq _ ih =>
    refine (scalarNet_perm l d hs List.perm_middle ls).trans ?_
    change response l d hs a (pre ++ xs) ls = _
    rw [eq]
    refine Eq.trans ?_ (scalarNet_perm l d hs List.perm_middle.symm ls)
    exact ih (b :: pre)

/-- **[G.38]** The scalar sum has the same failure convention as the
Dirac evaluator. The input lists are the actual vertex and line blocks. -/
noncomputable def scalarSum (l : ℝ) (d : ℂ) (hs : List (Fin n)) (vs ls : List (Piece n))
    (V L : List (List (Piece n))) : Option ℂ :=
  ((V.sections.product L.sections).mapM fun z =>
    scalarNet l d hs (vs ++ z.1) (ls ++ z.2)).map List.sum

/-- **[G.38]** A matching multiset of vertex responses suffices for
reindexing the entire sum. Other cubic vertices may occur in the context. -/
theorem scalarSum_relabel (l : ℝ) (d : ℂ) (e : Equiv.Perm (Fin n))
    {hs ks : List (Fin n)} {vs ls vs' ls' : List (Piece n)}
    {V L V' L' : List (List (Piece n))}
    (h : ks.Perm (hs.map e)) (a : Wiring e vs vs') (b : Wiring e ls ls')
    (hv : blocks (response l d ks ∘ Piece.rename e) V = blocks (response l d ks) V')
    (hp : blocks (signature e) L = blocks (signature (Equiv.refl _)) L') :
    scalarSum l d hs vs ls V L = scalarSum l d ks vs' ls' V' L' := by
  have p := (sections_perm hv).product (sections_perm hp)
  rw [← pairMap,← pairMap] at p
  have eq : (fun zs : List ℂ => (zs.map id).sum) = List.sum := by funext z; simp
  unfold scalarSum
  rw [← eq]
  refine sum_match p _ _ id id ?_
  intro x _ y he
  simp only [Option.map_id,id_eq]
  obtain ⟨hv',hl'⟩ := Prod.mk.inj he
  have hvp := Multiset.coe_eq_coe.mp hv'
  rw [← List.map_map] at hvp
  obtain ⟨zs,hz,hr⟩ := matchLists hvp
  refine (scalarNet_relabel l d e h (a.append (Wiring.of_perm e (.refl _)))
    (b.append (bundle (Multiset.coe_eq_coe.mp hl')))).symm.trans ?_
  refine (replace_each l d ks hr vs' _).trans ?_
  exact scalarNet_perm l d ks (List.Perm.append_left _ hz) _

/-- **[G.38]** Put a vertex colour into each alternative exactly once. -/
def paint (s : ℂ) (p : Piece n) : Piece n := {p with coeff := s * p.coeff}

/-- **[G.38]** The coloured alternatives of one actual three-gluon vertex. -/
noncomputable def painted (t : Term Γ) (H : HardSplit Γ) (σ : Assign Γ) (x : Fin Γ.g.nV) :=
  ((gggTermsD t H x).filterMap (cubic? (Γ := Γ))).map (paint (gluonPdfVertexColor σ x))

/-- **[G.38]** Expose the three actual alternatives in the order read
by the gluon and colour rules, allowing the ports to be renamed. -/
private theorem painted_slots (t : Term Γ) (H : HardSplit Γ) (σ : Assign Γ) (x : Fin Γ.g.nV)
    (hx : Γ.g.kind x = .ggg) (a b c : Fin Γ.g.nH)
    (hs : ((hList Γ x).filter fun i => Γ.g.field i = .gluon) = [a,b,c])
    (l : ℝ) (d : ℂ) (ks : List (Fin Γ.g.nH)) (e : Equiv.Perm (Fin Γ.g.nH)) :
    (↑((painted t H σ x).map (response l d ks ∘ Piece.rename e)) : Multiset (List (Piece Γ.g.nH) → List (Piece Γ.g.nH) → Option ℂ)) =
      cubicResponses l d ks (fun i => vtxLine t H (e.symm i))
        (fun i => adjOf (Γ.g.field (e.symm i)) (σ (e.symm i)).2)
        (if Γ.side x then -((4 * Real.pi : ℝ) : ℂ) else ((4 * Real.pi : ℝ) : ℂ))
        (e a) (e b) (e c) := by
  let w := (hList Γ x).filter fun i => Γ.g.field i = .gluon
  have ha : slotHE Γ x [.gluon,.gluon,.gluon] 0 = some a := by
    change w[0]? = some a
    rw [show w = _ from hs]; rfl
  have hb : slotHE Γ x [.gluon,.gluon,.gluon] 1 = some b := by
    change w[1]? = some b
    rw [show w = _ from hs]; rfl
  have hc : slotHE Γ x [.gluon,.gluon,.gluon] 2 = some c := by
    change w[2]? = some c
    rw [show w = _ from hs]; rfl
  have adj (i : Fin Γ.g.nH) : adjOf (Γ.g.field (e.symm (e i))) (σ (e.symm (e i))).2 =
      adjOf (Γ.g.field i) (σ i).2 := by rw [Equiv.symm_apply_apply]
  simp only [painted,gluonPdfVertexColor,hx,gggTermsD,ha,hb,hc,cubicResponses,
    adj,Equiv.symm_apply_apply]
  rw [response_metric l d ks _ (e c) (e a) (e b)]
  simp only [gggTermsAt,List.filterMap_cons,List.filterMap_nil,cubic?,List.map_cons,List.map_nil,paint,Function.comp_apply,Piece.rename,leg]


variable (v : Equiv.Perm (Fin Γ.g.nV)) (e : Equiv.Perm (Fin Γ.g.nH))

/-- **[G.38]** Transport the three actual alternatives at a vertex
as a multiset of functions on the rest of the scalar network. -/
theorem painted_relabel (wf : Γ.g.WellFormed) (σ : Assign Γ) (x : Fin Γ.g.nV)
    (hx : Γ.g.kind x = .ggg) (k : Kin nf) (R : MomentumRouting (Γ.relabel v e))
    (H : HardSplit (Γ.relabel v e)) (d : ℂ) (ks : List (Fin Γ.g.nH))
    (mem : ∀ i, Γ.g.vtx i = x → Γ.g.field i = .gluon → e i ∈ ks) :
    (↑((painted (Term.base k R) H (fun i => σ (e.symm i)) (v x)).map
      (response H.lsq d ks)) : Multiset (List (Piece Γ.g.nH) → List (Piece Γ.g.nH) → Option ℂ)) =
    ↑((painted (Term.base k R.unrelabel) ⟨H.dir,H.loops,H.lsq,H.extra⟩ σ x).map
      (response H.lsq d ks ∘ Piece.rename e)) := by
  have sig : (Γ.g.kind x).signature =
      some ({.gluon,.gluon,.gluon} : Multiset (FieldKind nf)) := by rw [hx]; rfl
  obtain hs | ⟨_,bad,_⟩ := wf.signature x _ sig
  case inr => rw [hx] at bad; cases bad
  have len := pdf_slot_count (Γ := Γ) x .gluon
  simp [hs] at len
  obtain ⟨a,b,c,habc⟩ := List.length_eq_three.mp len
  have hp := pdf_slots_perm (Γ := Γ) v e x .gluon
  erw [habc,List.map_cons,List.map_cons,List.map_cons,List.map_nil] at hp
  obtain ⟨i,j,r,hijr⟩ := List.length_eq_three.mp hp.length_eq
  have nd : [i,j,r].Nodup := by
    rw [← hijr]
    exact ((List.nodup_finRange _).filter _).filter _
  rw [hijr] at hp
  have members (y : Fin Γ.g.nH) (hy : y ∈ [a,b,c]) : e y ∈ ks := by
    rw [← habc] at hy
    simp [hList] at hy
    exact mem y hy.2 hy.1
  let τ : Assign (Γ.relabel v e) := fun y => σ (e.symm y)
  have hx' := (relabel_kind Γ v e x).trans hx
  have left := painted_slots (Term.base k R) H τ (v x) hx' i j r hijr H.lsq d ks (Equiv.refl _)
  have idr : Piece.rename (Equiv.refl (Fin (Γ.relabel v e).g.nH)) = id := by
    funext z
    simp [Piece.rename]
  rw [idr,Function.comp_id] at left
  refine left.trans ?_
  erw [painted_slots _ _ _ _ hx _ _ _ habc]
  simp only [Equiv.refl_apply,relabel_side]
  have lines : (fun i => vtxLine (Term.base k R.unrelabel) ⟨H.dir,H.loops,H.lsq,H.extra⟩ (e.symm i)) = (fun i => vtxLine (Term.base k R) H i) := by
    funext i
    obtain ⟨y,rfl⟩ := e.surjective i
    rw [Equiv.symm_apply_apply]
    rfl
  erw [lines]
  exact responses_perm H.lsq d ks (fun y => vtxLine (Γ := Γ.relabel v e) (Term.base k R) H y)
    (fun y => adjOf ((Γ.relabel v e).g.field y) (τ y).2)
    (if Γ.side x then -((4 * Real.pi : ℝ) : ℂ) else ((4 * Real.pi : ℝ) : ℂ))
    (e a) (e b) (e c) i j r hp nd
    (members a (by simp)) (members b (by simp)) (members c (by simp))
end DISFact.GE.GluonNet
