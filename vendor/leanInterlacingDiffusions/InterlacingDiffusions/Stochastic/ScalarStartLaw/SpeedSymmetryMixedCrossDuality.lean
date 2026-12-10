module

public import InterlacingDiffusions.Stochastic.ScalarStartLaw.SpeedSymmetryMixedOccupation

/-! Speed primitives intertwine the actual conservative mixed compact
resolvent with its dual, whose endpoint roles are reversed. -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal ProbabilityTheory Topology Interval

namespace InterlacingDiffusions.Stochastic

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {B : ℝ≥0 → Ω → ℝ} {hB : IsBrownianReal B P} {ℱ : Filtration ℝ≥0 mΩ}
  {hBa : StronglyAdapted ℱ B}
  {hind : ∀ s t, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P}
  {a b : ℝ → ℝ} {I : Set ℝ} {A l u C c : ℝ}

/-- Actual start-indexed mixed occupation, extended by zero in the starting
coordinate outside the compact interval. -/
def compactMixedOccupationExpectation
    (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
    (reflectLower : Bool) (rate : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  if h : x ∈ Icc l u then ∫ ω, (F ⟨x,h⟩).mixedDiscountOccupation reflectLower rate f ω ∂P else 0

/-- For tests vanishing at the primal absorbing endpoint, the actual two
conservative mixed compact resolvents obey the Appendix speed-primitive
identity. Reflection is on the left for the primal and on the right for its dual. -/
theorem compact_mixed_resolvent_intertwining
    (F : ∀ x : Icc l u, ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a b I A l x.val u C c)
    (R : ScalarDiffusionRegularOn a b I)
    (hc : c ∈ Ioo A C) (hAl : A < l) (hlu : l < u) (huC : u < C)
    (hseg : Icc A C ⊆ I) {y : ℝ} (hy : y ∈ Icc l u)
    (G : ScalarCompactReflectedScaleFamily P B hB ℱ hBa hind a (fun z => deriv a z - b z) I A l y u C c)
    {k rate : ℝ} (hk : 0 < k) (hRate : 0 < rate) (f : ℝ → ℝ) (hf : ContinuousOn f I)
    (hfu : f u = 0) :
    scalarSpeedIntegral a b c k l (compactMixedOccupationExpectation F true rate f) y =
      ∫ ω, G.mixedDiscountOccupation false rate (scalarSpeedIntegral a b c k l f) ω ∂P := by
  obtain ⟨v, hv, hEq, hL, hU⟩ := R.exists_compact_mixed_poisson hAl hlu huC hseg hRate f hf
  have hU₀ : v u = 0 := by rw [hU, hfu, zero_div]
  have hcI : c ∈ I := hseg (Ioo_subset_Icc_self hc)
  have hIn : Icc l u ⊆ I := (Icc_subset_Icc hAl.le huC.le).trans hseg
  have hJ : Icc l u ⊆ Ioo A C := fun _ hz => ⟨hAl.trans_le hz.1, hz.2.trans_lt huC⟩
  obtain ⟨hw, hg, hEq', hwL, hwU⟩ :=
    R.compact_mixed_speedPrimitive_dual hAl hlu huC hseg hc hk hRate hv hf hEq hL hU₀
  have hgL : scalarSpeedIntegral a b c k l f l = 0 := by simp [scalarSpeedIntegral]
  have hwL₀ : scalarSpeedIntegral a b c k l v l = 0 := by rw [hwL, hgL, zero_div]
  have hP := G.mixedDiscountOccupation_eq_poisson_of_zero R.dual hcI hAl hlu huC hseg hy false hRate
    (scalarSpeedIntegral a b c k l v) (scalarSpeedIntegral a b c k l f) hw (hg.mono hJ)
    hEq' hwU hwL₀ hgL
  rw [hP.2]
  unfold scalarSpeedIntegral
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le hy.1] at hz
  have hzu : z ∈ Icc l u := ⟨hz.1, hz.2.trans hy.2⟩
  change scalarSpeedDensity a b c k z * compactMixedOccupationExpectation F true rate f z = _
  rw [compactMixedOccupationExpectation, dite_eq_left hzu]
  have he := (F ⟨z,hzu⟩).mixedDiscountOccupation_eq_poisson_of_zero R hcI hAl hlu huC hseg hzu
    true hRate v f hv (hf.mono hIn) hEq hL hU₀ hfu
  rw [he.2]

end InterlacingDiffusions.Stochastic
