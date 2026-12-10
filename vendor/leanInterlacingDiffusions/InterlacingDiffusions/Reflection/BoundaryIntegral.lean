module

public import InterlacingDiffusions.Reflection.RegulatorSign
public import InterlacingDiffusions.Reflection.StieltjesPrimitive

/-! Actual regulator boundary cancellation. Contact is with respect to the
original Stieltjes measure, which can be singular to time volume. These are
pathwise identities; no process measurability or law identification is asserted. -/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Reflection

/-- A weight vanishing on the contact set has zero actual regulator integral.
No integrability premise is needed because the weight is zero almost everywhere. -/
theorem integral_Icc_eq_zero_of_contact (μ : Measure ℝ≥0) (X l g : ℝ≥0 → ℝ)
    (hc : ∀ᵐ t ∂μ, X t = l t) (hg : ∀ t, X t = l t → g t = 0)
    (a b : ℝ≥0) : (∫ t in Icc a b, g t ∂μ) = 0 := by
  have hz : g =ᵐ[μ] 0 := hc.mono (fun t ht => hg t ht)
  rw [integral_congr_ae (ae_restrict_of_ae hz)]
  simp

/-- The actual lower pushing measure cancels every weight zero at lower contact. -/
theorem TwoWallSolution.lower_integral_eq_zero {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (g : ℝ≥0 → ℝ)
    (hg : ∀ t, S.path t = l t → g t = 0) (a b : ℝ≥0) :
    (∫ t in Icc a b, g t ∂S.lowerPush.measure) = 0 :=
  integral_Icc_eq_zero_of_contact _ S.path l g S.ae_lower_contact hg a b

/-- The actual upper pushing measure cancels every weight zero at upper contact. -/
theorem TwoWallSolution.upper_integral_eq_zero {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (g : ℝ≥0 → ℝ)
    (hg : ∀ t, S.path t = r t → g t = 0) (a b : ℝ≥0) :
    (∫ t in Icc a b, g t ∂S.upperPush.measure) = 0 :=
  integral_Icc_eq_zero_of_contact _ S.path r g S.ae_upper_contact hg a b

/-- Both actual Stieltjes terms vanish for a weight satisfying both reflecting
boundary conditions, on every compact prefix including the zero prefix. -/
theorem TwoWallSolution.stieltjesNetPrimitive_eq_zero {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (g : ℝ≥0 → ℝ)
    (hl : ∀ t, S.path t = l t → g t = 0)
    (hu : ∀ t, S.path t = r t → g t = 0) (T : ℝ≥0) :
    stieltjesNetPrimitive S.lowerPush S.upperPush g T = 0 := by
  simp only [stieltjesNetPrimitive, stieltjesPrimitive,
    S.lower_integral_eq_zero g hl, S.upper_integral_eq_zero g hu, sub_self]

end InterlacingDiffusions.Reflection
