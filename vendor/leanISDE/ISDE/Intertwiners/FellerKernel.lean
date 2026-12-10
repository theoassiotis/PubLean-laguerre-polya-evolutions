import ISDE.Dynamics
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! The contraction operators on functions vanishing at infinity induced
by the Feller kernels of §2 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

variable {E F G : Type*} [TopologicalSpace E] [MeasurableSpace E]
  [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
  [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]

/-- The (C_0) mapping property in Definition 2.1. -/
def PreservesC0 (κ : Kernel E F) : Prop :=
  ∀ f : C₀(F, ℝ), ∃ g : C₀(E, ℝ), ∀ x, g x = ∫ y, f y ∂κ x

private noncomputable def c0KernelLinear (κ : Kernel E F) [IsMarkovKernel κ]
    (h : PreservesC0 κ) : C₀(F, ℝ) →ₗ[ℝ] C₀(E, ℝ) where
  toFun f := (h f).choose
  map_add' f g := by
    ext x
    simp only [(h (f + g)).choose_spec, ZeroAtInftyContinuousMap.add_apply,
      (h f).choose_spec, (h g).choose_spec]
    exact integral_add (f.toBCF.integrable (μ := κ x)) (g.toBCF.integrable (μ := κ x))
  map_smul' r f := by
    ext x
    simp only [(h (r • f)).choose_spec, ZeroAtInftyContinuousMap.smul_apply,
      (h f).choose_spec, RingHom.id_apply]
    exact integral_smul r f

private theorem norm_c0KernelLinear_le (κ : Kernel E F) [IsMarkovKernel κ]
    (h : PreservesC0 κ) (f : C₀(F, ℝ)) :
    ‖c0KernelLinear κ h f‖ ≤ ‖f‖ := by
  change ‖(c0KernelLinear κ h f).toBCF‖ ≤ ‖f.toBCF‖
  refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun x => ?_
  change ‖(h f).choose x‖ ≤ ‖f.toBCF‖
  rw [(h f).choose_spec]
  simpa using norm_integral_le_of_norm_le_const (μ := κ x)
    (Eventually.of_forall (BoundedContinuousFunction.norm_coe_le_norm f.toBCF))

/-- This is the action of the specified kernel, with its contraction bound. -/
noncomputable def c0Kernel (κ : Kernel E F) [IsMarkovKernel κ]
    (h : PreservesC0 κ) : C₀(F, ℝ) →L[ℝ] C₀(E, ℝ) :=
  (c0KernelLinear κ h).mkContinuous 1 fun f => by
    simpa only [one_mul] using norm_c0KernelLinear_le κ h f

@[simp]
theorem c0Kernel_apply (κ : Kernel E F) [IsMarkovKernel κ] (h : PreservesC0 κ)
    (f : C₀(F, ℝ)) (x : E) :
    c0Kernel κ h f x = ∫ y, f y ∂κ x :=
  (h f).choose_spec x

theorem norm_c0Kernel_le (κ : Kernel E F) [IsMarkovKernel κ] (h : PreservesC0 κ)
    (f : C₀(F, ℝ)) : ‖c0Kernel κ h f‖ ≤ ‖f‖ :=
  norm_c0KernelLinear_le κ h f

theorem c0Kernel_nonneg (κ : Kernel E F) [IsMarkovKernel κ] (h : PreservesC0 κ)
    (f : C₀(F, ℝ)) (hf : ∀ x, 0 ≤ f x) (x : E) :
    0 ≤ c0Kernel κ h f x := by
  rw [c0Kernel_apply]
  exact integral_nonneg hf

theorem PreservesC0.comp (κ : Kernel E F) (η : Kernel F G)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : PreservesC0 κ) (hη : PreservesC0 η) :
    PreservesC0 (η ∘ₖ κ) := by
  intro f
  refine ⟨c0Kernel κ hκ (c0Kernel η hη f), fun x => ?_⟩
  rw [c0Kernel_apply]
  simp_rw [c0Kernel_apply η]
  exact (Kernel.integral_comp (f.toBCF.integrable (μ := (η ∘ₖ κ) x))).symm

theorem c0Kernel_comp (κ : Kernel E F) (η : Kernel F G)
    [IsMarkovKernel κ] [IsMarkovKernel η] (hκ : PreservesC0 κ) (hη : PreservesC0 η) :
    c0Kernel (η ∘ₖ κ) (hκ.comp κ η hη) = (c0Kernel κ hκ).comp (c0Kernel η hη) := by
  ext f x
  rw [c0Kernel_apply, ContinuousLinearMap.comp_apply, c0Kernel_apply]
  simp_rw [c0Kernel_apply η]
  exact Kernel.integral_comp (f.toBCF.integrable (μ := (η ∘ₖ κ) x))

/-- Integrating a link test against a finite law equals integrating the
original test against its image under the kernel. -/
theorem integral_c0Kernel_measure_comp (κ : Kernel E F) [IsMarkovKernel κ]
    (h : PreservesC0 κ) (μ : Measure E) [IsFiniteMeasure μ] (f : C₀(F, ℝ)) :
    (∫ x, c0Kernel κ h f x ∂μ) = ∫ y, f y ∂κ ∘ₘ μ := by
  let K := Kernel.const Unit μ
  have hg : Integrable (f : F → ℝ) ((κ ∘ₖ K) ()) :=
    f.toBCF.integrable (μ := (κ ∘ₖ K) ())
  simp_rw [c0Kernel_apply]
  exact (Kernel.integral_comp hg).symm

section Semigroup

variable [OpensMeasurableSpace E]

/-- The (C_0) action of the specified Feller semigroup at time (t). -/
noncomputable def IsFeller.operator {P : MarkovSemigroup E} (hP : IsFeller P) (t : Time) :
    C₀(E, ℝ) →L[ℝ] C₀(E, ℝ) :=
  letI := P.markov t
  c0Kernel (P.kernel t) (hP.1 t)

@[simp]
theorem IsFeller.operator_apply {P : MarkovSemigroup E} (hP : IsFeller P)
    (t : Time) (f : C₀(E, ℝ)) (x : E) :
    hP.operator t f x = ∫ y, f y ∂P.kernel t x := by
  letI := P.markov t
  exact c0Kernel_apply _ _ _ _

theorem IsFeller.norm_operator_apply_le {P : MarkovSemigroup E} (hP : IsFeller P)
    (t : Time) (f : C₀(E, ℝ)) : ‖hP.operator t f‖ ≤ ‖f‖ := by
  letI := P.markov t
  exact norm_c0Kernel_le (P.kernel t) (hP.1 t) f

theorem IsFeller.operator_zero {P : MarkovSemigroup E} (hP : IsFeller P) :
    hP.operator 0 = ContinuousLinearMap.id ℝ C₀(E, ℝ) := by
  ext f x
  rw [hP.operator_apply, P.zero, Kernel.id_apply]
  exact integral_dirac' f x f.continuous.measurable.stronglyMeasurable

theorem IsFeller.operator_add {P : MarkovSemigroup E} (hP : IsFeller P) (s t : Time) :
    hP.operator (s + t) = (hP.operator s).comp (hP.operator t) := by
  letI := P.markov s
  letI := P.markov t
  ext f x
  rw [hP.operator_apply, P.add, ContinuousLinearMap.comp_apply, hP.operator_apply]
  simp_rw [hP.operator_apply]
  exact Kernel.integral_comp
    (f.toBCF.integrable (μ := (P.kernel t ∘ₖ P.kernel s) x))

/-- A compatible kernel relation gives the corresponding (C_0) operator relation. -/
theorem IsFeller.operator_intertwines {P : MarkovSemigroup F} {Q : MarkovSemigroup E}
    (hP : IsFeller P) (hQ : IsFeller Q) (κ : Kernel E F) [IsMarkovKernel κ]
    (hκ : PreservesC0 κ) (t : Time)
    (h : κ ∘ₖ Q.kernel t = P.kernel t ∘ₖ κ) :
    (hQ.operator t).comp (c0Kernel κ hκ) = (c0Kernel κ hκ).comp (hP.operator t) := by
  letI := Q.markov t
  letI := P.markov t
  ext f x
  simp only [ContinuousLinearMap.comp_apply, IsFeller.operator_apply, c0Kernel_apply]
  have hl := Kernel.integral_comp (κ := Q.kernel t) (η := κ) (a := x) (f := fun y => f y)
    (f.toBCF.integrable (μ := (κ ∘ₖ Q.kernel t) x))
  have hr := Kernel.integral_comp (κ := κ) (η := P.kernel t) (a := x) (f := fun y => f y)
    (f.toBCF.integrable (μ := (P.kernel t ∘ₖ κ) x))
  exact hl.symm.trans ((by rw [h] : (∫ y, f y ∂(κ ∘ₖ Q.kernel t) x) =
    ∫ y, f y ∂(P.kernel t ∘ₖ κ) x).trans hr)

end Semigroup

end ISDE
