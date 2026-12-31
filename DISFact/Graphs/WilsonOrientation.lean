import DISFact.Graphs.WilsonLine
import DISFact.Graphs.Model.SMChecks

/-!
# [G.39–41] Oriented emission words for a single side of the cut (#313)

Only the future orientation carries the Q7 rule. Traversal reversal changes list order,
without changing the cut side, assigning a pole prescription or identifying matrix elements.
The word runs from the operator out to the cut. Its scalar factors use signed half-edge
momenta as in [GE.E32d]. The colour letters are supplied in the chosen multiplication order,
with any dual representation or colour-flow slot convention fixed by the caller.
-/

namespace DISFact.WilsonOrientation

noncomputable section

/-- **[G.39]** Direction of the ray, independent of the side of the cut. -/
inductive Ray where
  | future
  | past

/-- **[G.39]** Side and ordered data on a ray. -/
structure Path (r : Ray) (α : Type*) where
  left : Bool
  ordered : List α

/-- **[G.39]** Read the same data in the opposite order. -/
def Path.backwards {r : Ray} {α : Type*} (p : Path r α) : Path r α :=
  ⟨p.left, p.ordered.reverse⟩

/-- **[G.39]** Reading a word backwards twice preserves the side and every emission. -/
theorem Path.backwards_backwards {r : Ray} {α : Type*} (p : Path r α) :
    p.backwards.backwards = p := by
  simp [backwards]

/-- **[GE.E32d]** Both half-edge momenta of the gluon and the vector at the vertex. -/
structure Emission (V : Type*) where
  atLine : LC
  atMate : LC
  vector : V

variable {V : Type*}

/-- **[GE.E32d]** Select the half-edge as in `eikEmissions`, then project on the DIS ray. -/
def plus (left : Bool) (e : Emission V) : ℝ :=
  wilsonDir.dot (if left then e.atLine else e.atMate)

/-- **[G.41]** The left projection uses the line end and the right uses its mate. -/
theorem plus_sides (e : Emission V) :
    plus true e = e.atLine.plus ∧ plus false e = e.atMate.plus :=
  ⟨dot_wilsonDir _, dot_wilsonDir _⟩

/-- **[G.40]** The left propagator uses exactly the Q7 denominator on the DIS ray. -/
theorem prop_left (k : LC) (δ : ℝ) :
    Model.SM.eikonalProp true k.plus δ = Complex.I / eikonalDenom wilsonDir k δ := by
  rw [(Model.SM.eikonalProp_eq k.plus δ).1, eikonalDenom, dot_wilsonDir, mul_comm Complex.I]

/-- **[N.W2]** Complex conjugation at fixed real momentum is separate from routing. -/
theorem prop_conj (p δ : ℝ) :
    Model.SM.eikonalProp false p δ = star (Model.SM.eikonalProp true p δ) :=
  (Model.SM.eikonalProp_eq p δ).2.2

variable [AddCommGroup V] [Module ℂ V] (g : LinearMap.BilinForm ℂ V) (G δ : ℝ) (n : V)

/-- **[N.W1]** Conjugate the scalar coupling on the right, with a common tensor slot. -/
theorem vertex_sides (x : V) :
    Model.SM.eikonalVertex g true G n x = Complex.I * G * g n x ∧
    Model.SM.eikonalVertex g false G n x = -(Complex.I * G) * g n x :=
  Model.SM.eikonalVertex_eq g G n x

/-- **[GE.E32d]** On the future ray, each uncut segment sees every remaining emission.
The cut segment has unit weight. Its measurement belongs to the PDF measure. -/
def futureFactors (left : Bool) : List (Emission V) → ℂ
  | [] => 1
  | e :: es =>
    Model.SM.eikonalProp left (((e :: es).map (plus left)).sum) δ *
    Model.SM.eikonalVertex g left G n e.vector * futureFactors left es

/-- **[N.W2]** Scalar rule for a future-pointing path with no opposite-ray rule. -/
def dis (p : Path .future (Emission V)) : ℂ :=
  futureFactors g G δ n p.left p.ordered

/-- **[N.W2]** With no emissions only the cut segment remains. -/
theorem dis_nil (left : Bool) : dis g G δ n ⟨left, []⟩ = 1 := rfl

/-- **[N.W2]** One emission supplies one vertex and one uncut segment. -/
theorem dis_one (left : Bool) (a : Emission V) :
    dis g G δ n ⟨left, [a]⟩ =
      Model.SM.eikonalProp left (plus left a) δ *
      Model.SM.eikonalVertex g left G n a.vector := by
  simp [dis, futureFactors]

/-- **[N.W2]** The operator-side denominator sees both gluons, the outer one only the last. -/
theorem dis_two (left : Bool) (a b : Emission V) :
    dis g G δ n ⟨left, [a,b]⟩ =
      Model.SM.eikonalProp left (plus left a + plus left b) δ *
      Model.SM.eikonalVertex g left G n a.vector *
      (Model.SM.eikonalProp left (plus left b) δ *
       Model.SM.eikonalVertex g left G n b.vector) := by
  simp [dis, futureFactors]

/-- **[GE.E9e]** A noncommuting pair of colour letters detects accidental word reversal. -/
theorem swapped_pair {r : Ray} {M : Type*} [Monoid M] (left : Bool) (a b : M)
    (h : a * b ≠ b * a) :
    let p : Path r M := ⟨left, [a,b]⟩
    p.ordered.prod ≠ p.backwards.ordered.prod := by
  simpa [Path.backwards] using h

/-- **[GE.E9e]** Matrix units supply a concrete order-sensitive regression test. -/
theorem matrix_order (left : Bool) :
    let p : Path .future (Matrix (Fin 2) (Fin 2) ℂ) :=
      ⟨left, [!![0, 1; 0, 0], !![0, 0; 1, 0]]⟩
    p.ordered.prod ≠ p.backwards.ordered.prod := by
  apply swapped_pair
  intro h
  have bad := congrArg (fun m : Matrix (Fin 2) (Fin 2) ℂ => m 0 0) h
  simp [Matrix.mul_apply, Fin.sum_univ_two] at bad

end
end DISFact.WilsonOrientation
