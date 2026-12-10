module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.Tactic

/-! Conditional expectation as an ambient real-L² continuous linear map. -/

@[expose] public section

open MeasureTheory

namespace LaguerreGeneral.Internal

noncomputable def realL2ConditionalExpectation {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) :
    (Ω →₂[P] ℝ) →L[ℝ] (Ω →₂[P] ℝ) :=
  (lpMeas ℝ ℝ m 2 P).subtypeL.comp (condExpL2 ℝ ℝ hm)

lemma realL2ConditionalExpectation_coeFn {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsFiniteMeasure P]
    (hm : m ≤ mΩ) (f : Ω →₂[P] ℝ) :
    (realL2ConditionalExpectation hm f : Ω → ℝ) =ᵐ[P] P[f | m] := by
  have h := (Lp.memLp f).condExpL2_ae_eq_condExp (𝕜 := ℝ) hm
  rw [Lp.toLp_coeFn] at h
  exact h

lemma realL2ConditionalExpectation_norm_le {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} (hm : m ≤ mΩ) (f : Ω →₂[P] ℝ) :
    ‖realL2ConditionalExpectation hm f‖ ≤ ‖f‖ :=
  norm_condExpL2_coe_le hm f

end LaguerreGeneral.Internal
