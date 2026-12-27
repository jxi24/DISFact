import DISFact.Assembly.HardKernelCt
import DISFact.Assembly.HardKernelTwoCut
import DISFact.Assembly.HardKernelVertexLoop

/-! Axioms of the P4.h13 results. Run with `lake env lean scripts/p4_h13_axioms.lean`. The `partonicDISValue` version
shows `sorryAx` because [G.37] has a TODO branch above order two. -/

#print axioms DISFact.PartonicEval.flatMatD_nested
#print axioms DISFact.PartonicEval.flatMatD_crossed
#print axioms DISFact.HardKernelReal.sum_disOneLoop_plus
#print axioms DISFact.HardKernelReal.sum_pair_oneLoop
#print axioms DISFact.HardKernelReal.realEmission_oneLoop
#print axioms DISFact.HardKernelReal.realEmission_agreement'
#print axioms DISFact.HardKernelReal.disOneLoop_ctCurrentLeft
#print axioms DISFact.HardKernelReal.disOneLoop_ctCurrentRight
#print axioms DISFact.HardKernelReal.disOneLoop_ctCutLeft
#print axioms DISFact.HardKernelReal.disOneLoop_ctCutRight
#print axioms DISFact.HardKernelReal.numerator_vertex
#print axioms DISFact.HardKernelReal.tendsto_vertex_minus
#print axioms DISFact.HardKernelReal.disOneLoop_vertexG
