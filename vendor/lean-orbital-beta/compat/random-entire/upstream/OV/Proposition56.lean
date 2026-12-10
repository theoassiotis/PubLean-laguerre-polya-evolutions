module

public import OV.ParameterRecovery
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Proposition 5.6: probability laws on parameters and Laguerre–Polya functions

Assiotis, arXiv:2202.03362v3, Definition 2.2 and Proposition 5.6. The LP class is
the image of equation (1), with the subspace compact-open topology and its Borel
sigma-algebra. Parameters uses Omega-hat; Omega has the transported topology
under the existing gamma2 correspondence, exactly as in Definition 2.1.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology

namespace OV

/-- The paper's normalized Laguerre–Polya class, represented by actual functions
with their inherited compact-open topology, not by a transported parameter topology. -/
noncomputable abbrev LaguerrePolya := range EContinuous

namespace LaguerrePolya

/-- Every member is entire independently of the probability-law correspondence. -/
theorem entire (f : LaguerrePolya) : Differentiable ℂ (f.val : ℂ → ℂ) := by
  obtain ⟨ω, hω⟩ := f.property
  rw [← hω]
  exact E_entire ω

@[simp] theorem value_zero (f : LaguerrePolya) : f.val 0 = 1 := by
  obtain ⟨ω, hω⟩ := f.property
  rw [← hω]
  exact (E_jet ω).value

end LaguerrePolya

/-- The homeomorphism proved in the proof of Proposition 5.6. -/
noncomputable def parameterHomeomorphLP : Parameters ≃ₜ LaguerrePolya where
  toEquiv := Equiv.ofInjective EContinuous EContinuous_injective
  continuous_toFun := continuous_EContinuous.subtype_mk _
  continuous_invFun := by
    apply continuous_iff_seqContinuous.mpr
    intro f g h
    apply tendsto_parameters_of_EContinuous
    change Tendsto (fun n => EContinuous ((Equiv.ofInjective EContinuous EContinuous_injective).symm
      (f n))) atTop (𝓝 (EContinuous ((Equiv.ofInjective EContinuous EContinuous_injective).symm g)))
    have hv := (continuous_subtype_val.tendsto g).comp h
    simpa only [Equiv.apply_ofInjective_symm, Function.comp_def] using hv

@[simp] theorem parameterHomeomorphLP_apply (ω : Parameters) :
    (parameterHomeomorphLP ω).val = EContinuous ω := rfl

instance : PolishSpace LaguerrePolya := parameterHomeomorphLP.symm.isClosedEmbedding.polishSpace

theorem LaguerrePolya.standardBorelSpace : StandardBorelSpace LaguerrePolya := inferInstance

/-- LP is also a Borel subset of the ambient continuous-function space. -/
theorem measurableSet_range_EContinuous : MeasurableSet (range EContinuous) :=
  (continuous_EContinuous.measurable.measurableEmbedding EContinuous_injective).measurableSet_range

/-- Borel identification of random parameters and random LP functions. -/
noncomputable def parameterMeasurableEquivLP : Parameters ≃ᵐ LaguerrePolya :=
  parameterHomeomorphLP.toMeasurableEquiv

/-- T_* in Proposition 5.6: pushforward by the explicit canonical-product map. -/
noncomputable def parameterLawPushforward (ν : ProbabilityMeasure Parameters) :
    ProbabilityMeasure LaguerrePolya := ν.map parameterHomeomorphLP

/-- Recover the parameter law by the inverse of the canonical-product map. -/
noncomputable def functionLawPullback (μ : ProbabilityMeasure LaguerrePolya) :
    ProbabilityMeasure Parameters := μ.map parameterHomeomorphLP.symm

@[simp] theorem functionLawPullback_parameterLawPushforward (ν : ProbabilityMeasure Parameters) :
    functionLawPullback (parameterLawPushforward ν) = ν := by
  apply Subtype.ext
  change Measure.map parameterHomeomorphLP.symm
    (Measure.map parameterHomeomorphLP (ν : Measure Parameters)) = (ν : Measure Parameters)
  rw [Measure.map_map parameterHomeomorphLP.symm.measurable parameterHomeomorphLP.measurable]
  simp

@[simp] theorem parameterLawPushforward_functionLawPullback (μ : ProbabilityMeasure LaguerrePolya) :
    parameterLawPushforward (functionLawPullback μ) = μ := by
  apply Subtype.ext
  change Measure.map parameterHomeomorphLP
    (Measure.map parameterHomeomorphLP.symm (μ : Measure LaguerrePolya)) = (μ : Measure LaguerrePolya)
  rw [Measure.map_map parameterHomeomorphLP.measurable parameterHomeomorphLP.symm.measurable]
  simp

/-- The probability-law equivalence, with inverse given by recovery of parameters. -/
noncomputable def parameterLawEquivLP :
    ProbabilityMeasure Parameters ≃ ProbabilityMeasure LaguerrePolya where
  toFun := parameterLawPushforward
  invFun := functionLawPullback
  left_inv := functionLawPullback_parameterLawPushforward
  right_inv := parameterLawPushforward_functionLawPullback

/-- **Proposition 5.6**: the pushforward map T_* is well-defined and bijective. -/
theorem proposition_5_6 : Function.Bijective parameterLawPushforward := parameterLawEquivLP.bijective

/-- Explicit event formula identifying this map with the paper's pushforward. -/
theorem parameterLawPushforward_apply (ν : ProbabilityMeasure Parameters)
    {s : Set LaguerrePolya} (hs : MeasurableSet s) :
    (parameterLawPushforward ν : Measure LaguerrePolya) s =
      (ν : Measure Parameters) (parameterHomeomorphLP ⁻¹' s) :=
  Measure.map_apply parameterHomeomorphLP.measurable hs

/-- Every Borel probability law on LP has exactly one parameter law. -/
theorem existsUnique_parameterLaw (μ : ProbabilityMeasure LaguerrePolya) :
    ∃! ν : ProbabilityMeasure Parameters, parameterLawPushforward ν = μ := by
  refine ⟨functionLawPullback μ, parameterLawPushforward_functionLawPullback μ, ?_⟩
  intro ν hν
  exact proposition_5_6.injective (hν.trans (parameterLawPushforward_functionLawPullback μ).symm)

/-- In fact T_* is a homeomorphism for the weak topologies on probability laws. -/
noncomputable def parameterLawHomeomorphLP :
    ProbabilityMeasure Parameters ≃ₜ ProbabilityMeasure LaguerrePolya where
  toEquiv := parameterLawEquivLP
  continuous_toFun := ProbabilityMeasure.continuous_map parameterHomeomorphLP.continuous
  continuous_invFun := ProbabilityMeasure.continuous_map parameterHomeomorphLP.symm.continuous

end OV
