import GLNSpde.Entire.GLLogarithmicPathResidual
import GLNSpde.Entire.LogarithmicCovariationJointContinuity

/-! Joint continuity of the positive logarithmic bracket on its full
zero-free domain. -/

noncomputable section

open Set

namespace GLNSpde
open Draft

/-- Jointly varying the entire function and both spectral arguments is
continuous wherever neither evaluation vanishes. -/
theorem continuousOn_glLogCovariationDensity_offZero :
    ContinuousOn (fun q : LPPlus × (ℂ × ℂ) => glLogCovariationDensity q.1.val q.2.1 q.2.2)
      {q | q.1.val.val q.2.1 ≠ 0 ∧ q.1.val.val q.2.2 ≠ 0} := by
  let S : Set (LPPlus × (ℂ × ℂ)) := {q | q.1.val.val q.2.1 ≠ 0 ∧ q.1.val.val q.2.2 ≠ 0}
  let J (q : LPPlus × (ℂ × ℂ)) : Entire × (ℂ × ℂ) := (q.1.val, q.2)
  have hJ : Continuous J := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  have hMap : MapsTo J S {q | q.1.val q.2.1 ≠ 0 ∧ q.1.val q.2.2 ≠ 0} := fun _ h => h
  have h := (continuousOn_logarithmicCovariationMixedDeriv_offZero 1).comp hJ.continuousOn hMap
  simpa only [J, S, one_mul, glLogCovariationDensity, Function.comp_def] using h

end GLNSpde
