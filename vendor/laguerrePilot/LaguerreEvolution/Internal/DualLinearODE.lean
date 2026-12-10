module

public import LaguerreEvolution.Internal.ForwardLinearODE
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-! Forward-time uniqueness on the continuous dual. Moment curves evolve in
this space, without any polynomiality assumption in the initial state. -/

@[expose] public section

open Set

namespace LaguerreGeneral.Internal

noncomputable def dualCoordinateOperator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) : (E →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ E E ℝ).flip A

lemma dualCoordinateOperator_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) : dualCoordinateOperator A φ = φ.comp A := rfl

noncomputable def dualExponentialCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) : ℝ → E →L[ℝ] ℝ :=
  fun t => φ.comp (NormedSpace.exp (t • A))

lemma dualExponentialCurve_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) : dualExponentialCurve A φ 0 = φ := by
  ext v
  simp only [dualExponentialCurve, zero_smul, NormedSpace.exp_zero,
    ContinuousLinearMap.comp_apply, one_apply_eq_self]

lemma dualExponentialCurve_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (t : ℝ) (v : E) :
    dualExponentialCurve A φ t v = φ (linearExponentialFlow A v t) := rfl

set_option backward.isDefEq.respectTransparency false in
lemma hasDerivAt_dualExponentialCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (t : ℝ) :
    HasDerivAt (dualExponentialCurve A φ)
      (dualCoordinateOperator A (dualExponentialCurve A φ t)) t := by
  have h := ((ContinuousLinearMap.compL ℝ E E ℝ φ).hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_exp_smul_const A t))
  convert! h using 1

lemma dualExponentialCurve_eq_linearExponentialFlow
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) :
    dualExponentialCurve A φ = linearExponentialFlow (dualCoordinateOperator A) φ := by
  exact linearExponentialFlow_unique _ φ _ (dualExponentialCurve_zero A φ)
    (hasDerivAt_dualExponentialCurve A φ)

lemma dualExponentialCurve_unique_of_integral_eq_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ) (m : ℝ → E →L[ℝ] ℝ)
    (hm : ContinuousOn m (Ici 0))
    (heq : ∀ t ∈ Ici 0, m t = φ + ∫ s in (0 : ℝ)..t, (m s).comp A) :
    EqOn m (dualExponentialCurve A φ) (Ici 0) := by
  rw [dualExponentialCurve_eq_linearExponentialFlow]
  exact linearExponentialFlow_unique_of_integral_eq_Ici (dualCoordinateOperator A) φ m hm heq

set_option backward.isDefEq.respectTransparency false in
/-- Scalar moment equations determine the dual flow in finite dimension.
Continuity in operator norm and vector integral identities are proved here,
not added to the scalar hypotheses. This is an internal conditional analytic
lemma; it does not establish a moment equation for any diffusion. -/
lemma dualExponentialCurve_unique_of_scalar_integral_eq_Ici
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (A : E →L[ℝ] E) (φ : E →L[ℝ] ℝ)
    (m : ℝ → E →L[ℝ] ℝ)
    (hm : ∀ v : E, ContinuousOn (fun t => m t v) (Ici 0))
    (heq : ∀ t ∈ Ici 0, ∀ v : E, m t v = φ v + ∫ s in (0 : ℝ)..t, m s (A v)) :
    ∀ t ∈ Ici 0, ∀ v : E, m t v = φ (linearExponentialFlow A v t) := by
  have hc : ContinuousOn m (Ici 0) := continuousOn_clm_apply.mpr hm
  have heq' (t : ℝ) (ht : t ∈ Ici 0) : m t = φ + ∫ s in (0 : ℝ)..t, (m s).comp A := by
    have hcA : ContinuousOn (fun s => (m s).comp A) (Ici 0) :=
      (dualCoordinateOperator A).continuous.comp_continuousOn hc
    have hi : IntervalIntegrable (fun s => (m s).comp A) MeasureTheory.volume 0 t :=
      (hcA.mono (by simpa only [uIcc_of_le ht] using Icc_subset_Ici_self)).intervalIntegrable
    ext v
    simp only [add_apply, ContinuousLinearMap.intervalIntegral_apply hi,
      ContinuousLinearMap.comp_apply]
    exact heq t ht v
  have h := dualExponentialCurve_unique_of_integral_eq_Ici A φ m hc heq'
  intro t ht v
  rw [h ht, dualExponentialCurve_apply]

end LaguerreGeneral.Internal
