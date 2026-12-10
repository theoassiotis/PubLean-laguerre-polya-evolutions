import ISDE.Theorem1_3Reduction
import ISDE.Finite.Proposition3_7

namespace ISDE

/-- Theorem 1.3 of arXiv:2408.00717v2. -/
theorem theorem1_3 : Theorem1_3 :=
  theorem1_3_of_finite_symmetric_cores fun η n =>
    Finite.finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric η (n + 1)

end ISDE
