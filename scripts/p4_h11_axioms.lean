import DISFact.Assembly.OrderTwoLadderReduce

/-! Axiom check for [P4.h11.c1]–[P4.h11.c4]: none may show `sorryAx`.
Run: `FULL=1 scripts/icer/remote.sh env lean scripts/p4_h11_axioms.lean`. -/

#print axioms DISFact.OrderTwo.evalD_ladder_top_relabel
#print axioms DISFact.OrderTwo.pdfGraphValue_ladder_relabel
#print axioms DISFact.OrderTwo.pdfGraphValue_ladder_closed
#print axioms DISFact.OrderTwo.ladder_top_class
#print axioms DISFact.OrderTwo.evalD_ladder_top_of_integral
