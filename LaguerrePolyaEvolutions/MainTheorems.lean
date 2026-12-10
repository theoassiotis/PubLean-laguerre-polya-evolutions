import LaguerrePolyaEvolutions.AhnEntrance
import LaguerrePolyaEvolutions.SignedDualExit
import LaguerrePolyaEvolutions.SignedDualMixedDoobDensity
import LaguerrePolyaEvolutions.SignedDualMixedLaw

/-! The checked results at the exact statement types of Assiotis–Li,
arXiv:2611.08073v1. -/

namespace LaguerrePolyaEvolutions

/-- The complete positive and signed well-posedness theorem. -/
theorem theorem1_2_proved : theorem1_2 :=
  theorem1_2_of_mixedSignedDual signedDualMixedExternalInput_proved

end LaguerrePolyaEvolutions
