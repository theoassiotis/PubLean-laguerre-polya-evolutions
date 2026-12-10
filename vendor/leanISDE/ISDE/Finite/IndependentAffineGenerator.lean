import ISDE.Finite.IndependentAffineDynkin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The right derivative of the independent product transition expectation
on the paper's compact smooth tests. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff NNReal Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem exists_nnreal_bound_of_compactSupport {E : Type*} [TopologicalSpace E]
    {f : E → ℝ} (hf : Continuous f) (hc : HasCompactSupport f) :
    ∃ C : ℝ≥0, ∀ x, ‖f x‖ ≤ (C:ℝ) := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C.toNNReal, fun x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · exact (hC x hx).trans (Real.le_coe_toNNReal _)
  · rw [image_eq_zero_of_notMem_tsupport hx, norm_zero]
    exact C.toNNReal.coe_nonneg

private theorem hasCompactSupport_independentAffineGenerator (b : ℝ)
    {f : (Fin N → ℝ) → ℝ} (hK : HasCompactSupport f) :
    HasCompactSupport (independentAffineGenerator b f) := by
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ isClosed_closure
  intro x hx
  contrapose! hx
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := notMem_tsupport_iff_eventuallyEq.mp hx
  have h₁ : fderiv ℝ f x = 0 := by simpa only [fderiv_fun_const, fderiv_zero, Pi.zero_apply] using he.fderiv_eq (𝕜 := ℝ)
  have h₂ : fderiv ℝ (fderiv ℝ f) x = 0 := by
    simpa only [fderiv_fun_const, fderiv_zero, Pi.zero_apply] using (he.fderiv (𝕜 := ℝ)).fderiv_eq (𝕜 := ℝ)
  simp [Function.mem_support, independentAffineGenerator, vectorPartial, vectorSecondPartial, h₁, h₂]

theorem exists_independentAffineGenerator_bounds (b : ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) :
    ∃ Cf Cσ CL : ℝ≥0, (∀ z, ‖f z‖ ≤ (Cf:ℝ)) ∧
      (∀ i z, ‖vectorPartial f i z * z i‖ ≤ (Cσ:ℝ)) ∧
      (∀ z, ‖independentAffineGenerator b f z‖ ≤ (CL:ℝ)) := by
  obtain ⟨Cf, hCf⟩ := exists_nnreal_bound_of_compactSupport hf.continuous hK
  obtain ⟨CL, hCL⟩ := exists_nnreal_bound_of_compactSupport (continuous_independentAffineGenerator b hf)
    (hasCompactSupport_independentAffineGenerator b hK)
  have h (i : Fin N) : ∃ C : ℝ≥0, ∀ z, ‖vectorPartial f i z * z i‖ ≤ (C:ℝ) :=
    exists_nnreal_bound_of_compactSupport ((vectorPartial_continuous f hf i).mul (continuous_apply i))
      (hK.fderiv_apply (𝕜 := ℝ) (Pi.single i 1)).mul_right
  choose C hC using h
  refine ⟨Cf, univ.sup C, CL, hCf, fun i z => (hC i z).trans ?_, hCL⟩
  exact NNReal.coe_mono (Finset.le_sup (f := C) (mem_univ i))

/-- The product transition expectation has the paper's full independent
generator as its right derivative at zero. -/
theorem hasDerivWithinAt_independentAffineProcess_zero (D : SourceBrownianBasis 1 Ω P)
    (b : ℝ) (x : Fin N → ℝ) {f : (Fin N → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 f) (hK : HasCompactSupport f) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ w, f (independentAffineProcess D b x t.toNNReal w) ∂Measure.pi (fun _ : Fin N => P))
      (independentAffineGenerator b f x) (Ici (0:ℝ)) 0 := by
  obtain ⟨Cf, Cσ, CL, hCf, hCσ, hCL⟩ := exists_independentAffineGenerator_bounds b hf hK
  let X := independentAffineProcess D b x
  let μ := Measure.pi (fun _ : Fin N => P)
  let L := independentAffineGenerator b f
  let G (r : ℝ) := ∫ w, L (X r.toNNReal w) ∂μ
  have hG : Continuous G := by
    have hLc := continuous_independentAffineGenerator b hf
    apply continuous_of_dominated (bound := fun _ => (CL:ℝ))
    · intro r
      exact (hLc.measurable.comp (measurable_independentAffineProcess D b x r.toNNReal)).aestronglyMeasurable
    · intro r
      exact Eventually.of_forall fun w => hCL (X r.toNNReal w)
    · exact integrable_const _
    · exact (ae_continuous_independentAffineProcess D b x).mono fun _ hw =>
        hLc.comp (hw.comp continuous_real_toNNReal)
  have hG0 : G 0 = L x := by
    simp only [G, Real.toNNReal_zero]
    rw [integral_congr_ae ((ae_independentAffineProcess_zero D b x).mono fun _ hw => congrArg L hw)]
    simp
  have hd := intervalIntegral.integral_hasDerivAt_right (a := (0:ℝ)) (b := (0:ℝ))
    (hG.intervalIntegrable _ _) hG.stronglyMeasurable.stronglyMeasurableAtFilter hG.continuousAt
  rw [hG0] at hd
  apply ((hd.const_add (f x)).hasDerivWithinAt (s := Ici (0:ℝ))).congr
  · intro t ht
    have ht' : 0 ≤ t := ht
    rw [intervalIntegral.integral_of_le ht']
    have h := independentAffineProcess_dynkin D b x t.toNNReal hf Cf Cσ CL hCf hCσ hCL
    change (∫ w, f (X t.toNNReal w) ∂μ) = f x +
      ∫ r in Ioc (0:ℝ) ((t.toNNReal : ℝ≥0):ℝ), G r at h
    rwa [Real.coe_toNNReal _ ht'] at h
  · have h := independentAffineProcess_dynkin D b x 0 hf Cf Cσ CL hCf hCσ hCL
    simpa using h

end ISDE.Finite
