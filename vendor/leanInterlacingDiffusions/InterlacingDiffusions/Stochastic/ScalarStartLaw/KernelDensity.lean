module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.RadonNikodym

/-! Joint Lebesgue densities of finite real-valued kernels. A Gaussian reference
is finite and equivalent to Lebesgue measure. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Function
open scoped NNReal ENNReal

namespace InterlacingDiffusions.Stochastic.ScalarStartLaw

/-- A finite kernel whose every slice is absolutely continuous has one joint
Lebesgue density representing every slice. -/
theorem exists_joint_lebesgue_density {A : Type*} [MeasurableSpace A]
    (κ : Kernel A ℝ) [IsFiniteKernel κ] (hac : ∀ a, κ a ≪ volume) :
    ∃ d : A → ℝ → ℝ≥0∞, Measurable (uncurry d) ∧
      ∀ a, κ a = volume.withDensity (d a) := by
  let η : Kernel A ℝ := Kernel.const _ (gaussianReal 0 1)
  let : IsFiniteKernel η := inferInstanceAs (IsFiniteKernel (Kernel.const _ (gaussianReal 0 1)))
  let d : A → ℝ → ℝ≥0∞ := fun a z => gaussianPDF 0 1 z * κ.rnDeriv η a z
  have hdm : Measurable (uncurry d) :=
    ((measurable_gaussianPDF 0 1).comp measurable_snd).mul (κ.measurable_rnDeriv η)
  refine ⟨d,hdm,?_⟩
  intro a
  have hκ : κ a ≪ η a := (hac a).trans
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have he := Kernel.withDensity_rnDeriv_eq hκ
  rw [Kernel.withDensity_apply _ (κ.measurable_rnDeriv η),
    show η a = gaussianReal 0 1 from rfl] at he
  change κ a = volume.withDensity (gaussianPDF 0 1 * κ.rnDeriv η a)
  rw [withDensity_mul _ (measurable_gaussianPDF 0 1) (κ.measurable_rnDeriv_right η a)]
  exact he.symm.trans (congrArg (fun ν => ν.withDensity (κ.rnDeriv η a))
    (gaussianReal_of_var_ne_zero _ one_ne_zero))

/-- The same density can be chosen real-valued and integrable at every
parameter. Nonnegativity is pointwise and the measure equality is slice-wise. -/
theorem exists_joint_real_lebesgue_density {A : Type*} [MeasurableSpace A]
    (κ : Kernel A ℝ) [IsFiniteKernel κ] (hac : ∀ a, κ a ≪ volume) :
    ∃ d : A → ℝ → ℝ, Measurable (uncurry d) ∧
      (∀ a z, 0 ≤ d a z) ∧ ∀ a, Integrable (d a) volume ∧
        κ a = volume.withDensity (fun z => ENNReal.ofReal (d a z)) := by
  obtain ⟨d,hd,he⟩ := exists_joint_lebesgue_density κ hac
  refine ⟨fun a z => (d a z).toReal,hd.ennreal_toReal,fun _ _ => ENNReal.toReal_nonneg,?_⟩
  intro a
  have hm : Measurable (d a) := hd.comp measurable_prodMk_left
  have hfin : (∫⁻ z, d a z ∂volume) < ∞ := by
    rw [← setLIntegral_univ,← withDensity_apply _ MeasurableSet.univ,← he a]
    exact measure_lt_top _ _
  have hEq : (fun z => ENNReal.ofReal (d a z).toReal) =ᵐ[volume] d a := by
    filter_upwards [ae_lt_top hm hfin.ne] with z hz
    exact ENNReal.ofReal_toReal hz.ne
  refine ⟨⟨hm.ennreal_toReal.aestronglyMeasurable,?_⟩,?_⟩
  · exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => ENNReal.toReal_nonneg)).mpr
      ((lintegral_congr_ae hEq).trans_lt hfin)
  · exact (he a).trans (withDensity_congr_ae hEq.symm)

end InterlacingDiffusions.Stochastic.ScalarStartLaw
