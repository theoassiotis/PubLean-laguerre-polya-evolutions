module

public import InterlacingDiffusions.Reflection.TwoWallUniqueness
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The deterministic regulator sign inequality underlying the boundary term
in the Yamada--Watanabe comparison argument. All measures and integrals below
are actual Stieltjes measures and Bochner integrals. No stochastic Itô claim is made. -/

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Reflection

/-- An actual noncontact null set and the wall inequality imply almost-everywhere contact. -/
theorem ae_contact_of_noncontact_null (μ : Measure ℝ≥0) (f g : ℝ≥0 → ℝ)
    (hfg : ∀ t, f t ≤ g t) (hnull : μ {t | f t < g t} = 0) :
    ∀ᵐ t ∂μ, f t = g t := by
  have hnot : ∀ᵐ t ∂μ, ¬f t < g t := by
    rw [ae_iff]
    simpa only [not_not] using hnull
  filter_upwards [hnot] with t ht
  exact le_antisymm (hfg t) (le_of_not_gt ht)

theorem TwoWallSolution.ae_lower_contact {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) : ∀ᵐ t ∂S.lowerPush.measure, S.path t = l t :=
  (ae_contact_of_noncontact_null _ l S.path S.lower_bound S.lower_contact).mono
    (fun _ h => h.symm)

theorem TwoWallSolution.ae_upper_contact {z l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) : ∀ᵐ t ∂S.upperPush.measure, S.path t = r t :=
  ae_contact_of_noncontact_null _ S.path r S.upper_bound S.upper_contact

/-- Every continuous gap test is integrable against each regulator on compact time intervals. -/
theorem TwoWallSolution.integrableOn_regulator_test {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r)
    (φ : C(ℝ, ℝ)) (a b : ℝ≥0) (k : StieltjesFunction ℝ≥0) :
    IntegrableOn (fun t => φ (S.path t - T.path t)) (Icc a b) k.measure :=
  (φ.continuous.comp (S.path.continuous.sub T.path.continuous)).continuousOn.integrableOn_compact
    isCompact_Icc

/-- The contribution of both lower and upper regulators is nonpositive for any
continuous sign-compatible gap test. This holds on every compact interval. -/
theorem TwoWallSolution.regulator_sign_on_Icc {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r)
    (φ : C(ℝ, ℝ)) (hφneg : ∀ u, u ≤ 0 → φ u ≤ 0)
    (hφpos : ∀ u, 0 ≤ u → 0 ≤ φ u) (a b : ℝ≥0) :
    (∫ t in Icc a b, φ (S.path t - T.path t) ∂S.lowerPush.measure) -
      (∫ t in Icc a b, φ (S.path t - T.path t) ∂S.upperPush.measure) -
      (∫ t in Icc a b, φ (S.path t - T.path t) ∂T.lowerPush.measure) +
      (∫ t in Icc a b, φ (S.path t - T.path t) ∂T.upperPush.measure) ≤ 0 := by
  have hSL : (∫ t in Icc a b, φ (S.path t - T.path t) ∂S.lowerPush.measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae S.ae_lower_contact] with t ht
    apply hφneg
    rw [ht]
    exact sub_nonpos.mpr (T.lower_bound t)
  have hSU : 0 ≤ (∫ t in Icc a b, φ (S.path t - T.path t) ∂S.upperPush.measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae S.ae_upper_contact] with t ht
    apply hφpos
    rw [ht]
    exact sub_nonneg.mpr (T.upper_bound t)
  have hTL : 0 ≤ (∫ t in Icc a b, φ (S.path t - T.path t) ∂T.lowerPush.measure) := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_of_ae T.ae_lower_contact] with t ht
    apply hφpos
    rw [ht]
    exact sub_nonneg.mpr (S.lower_bound t)
  have hTU : (∫ t in Icc a b, φ (S.path t - T.path t) ∂T.upperPush.measure) ≤ 0 := by
    apply integral_nonpos_of_ae
    filter_upwards [ae_restrict_of_ae T.ae_upper_contact] with t ht
    apply hφneg
    rw [ht]
    exact sub_nonpos.mpr (S.upper_bound t)
  linarith

theorem TwoWallSolution.regulator_sign {z z' l r : C(ℝ≥0, ℝ)}
    (S : TwoWallSolution z l r) (T : TwoWallSolution z' l r) (t : ℝ≥0) :
    (∫ s in Icc 0 t, (S.path s - T.path s) ∂S.lowerPush.measure) -
      (∫ s in Icc 0 t, (S.path s - T.path s) ∂S.upperPush.measure) -
      (∫ s in Icc 0 t, (S.path s - T.path s) ∂T.lowerPush.measure) +
      (∫ s in Icc 0 t, (S.path s - T.path s) ∂T.upperPush.measure) ≤ 0 :=
  S.regulator_sign_on_Icc T ⟨id, continuous_id⟩ (fun _ h => h) (fun _ h => h) 0 t

end InterlacingDiffusions.Reflection
