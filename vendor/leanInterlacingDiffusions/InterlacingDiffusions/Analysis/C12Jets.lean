module

public import LaguerreEvolution.Internal.FiniteVectorTaylor
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic

/-! Separate C¹ time and C² space jets. There is no mixed or second time
regularity in this carrier. -/

@[expose] public section

open Set
open scoped Topology BigOperators

namespace InterlacingDiffusions.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A globally defined test with jointly continuous separate C¹,² jets. -/
structure C12Jets (F : ℝ → E → ℝ) where
  time : ℝ → E → ℝ
  space : ℝ → E → E →L[ℝ] ℝ
  hessian : ℝ → E → E →L[ℝ] (E →L[ℝ] ℝ)
  continuous_value : Continuous (Function.uncurry F)
  continuous_time : Continuous (Function.uncurry time)
  continuous_space : Continuous (Function.uncurry space)
  continuous_hessian : Continuous (Function.uncurry hessian)
  hasDerivAt_time : ∀ t x, HasDerivAt (fun s => F s x) (time t x) t
  hasFDerivAt_space : ∀ t x, HasFDerivAt (F t) (space t x) x
  hasFDerivAt_hessian : ∀ t x, HasFDerivAt (space t) (hessian t x) x

namespace C12Jets

variable {F : ℝ → E → ℝ} (J : C12Jets F)

lemma space_eq_fderiv (t : ℝ) (x : E) : J.space t x = fderiv ℝ (F t) x :=
  (J.hasFDerivAt_space t x).fderiv.symm

lemma hessian_eq_fderiv (t : ℝ) (x : E) :
    J.hessian t x = fderiv ℝ (fderiv ℝ (F t)) x := by
  rw [← show J.space t = fderiv ℝ (F t) from funext (J.space_eq_fderiv t)]
  exact (J.hasFDerivAt_hessian t x).fderiv.symm

lemma contDiff_space (J : C12Jets F) (t : ℝ) : ContDiff ℝ 2 (F t) := by
  apply contDiff_succ_iff_hasFDerivAt.mpr
  refine ⟨J.space t, ?_, J.hasFDerivAt_space t⟩
  apply contDiff_one_iff_hasFDerivAt.mpr
  refine ⟨J.hessian t, ?_, J.hasFDerivAt_hessian t⟩
  exact J.continuous_hessian.comp (continuous_const.prodMk continuous_id)

section Coordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {G : ℝ → (ι → ℝ) → ℝ} (K : C12Jets G)

/-- Spatial coordinate derivative in the pinned Laguerre convention. -/
noncomputable def «partial» (i : ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  K.space t x (Pi.single i 1)

/-- Ordered spatial Hessian coordinate in the pinned Laguerre convention. -/
noncomputable def secondPartial (i j : ι) (t : ℝ) (x : ι → ℝ) : ℝ :=
  K.hessian t x (Pi.single i 1) (Pi.single j 1)

lemma continuous_partial (i : ι) : Continuous (Function.uncurry (K.partial i)) :=
  K.continuous_space.clm_apply continuous_const

lemma continuous_secondPartial (i j : ι) :
    Continuous (Function.uncurry (K.secondPartial i j)) :=
  (K.continuous_hessian.clm_apply continuous_const).clm_apply continuous_const

lemma partial_eq_fderiv (i : ι) (t : ℝ) (x : ι → ℝ) :
    K.partial i t x = fderiv ℝ (G t) x (Pi.single i 1) := by
  rw [«partial», K.space_eq_fderiv]

lemma secondPartial_eq_fderiv (i j : ι) (t : ℝ) (x : ι → ℝ) :
    K.secondPartial i j t x =
      fderiv ℝ (fderiv ℝ (G t)) x (Pi.single i 1) (Pi.single j 1) := by
  rw [secondPartial, K.hessian_eq_fderiv]

end Coordinates
end C12Jets
end InterlacingDiffusions.Analysis
