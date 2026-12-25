import DISFact.Assembly.OrderTwoLadderSum

/-! Axiom check for [P4.h11]: only `sum_ladder_top_eq_pdfLadder` may show `sorryAx` (through [P4.h11.c3]).
Run: `scripts/icer/remote.sh env lean scripts/p4_h11_axioms.lean`. -/

#print axioms DISFact.OrderTwo.evalD_ladder_top_relabel
#print axioms DISFact.OrderTwo.pdfGraphValue_ladder_relabel
#print axioms DISFact.OrderTwo.pdfGraphValue_ladder_closed
#print axioms DISFact.OrderTwo.ladder_top_class
#print axioms DISFact.OrderTwo.evalD_ladder_top_of_integral
#print axioms DISFact.OrderTwo.sum_ladder_top_eq_pdfLadder
