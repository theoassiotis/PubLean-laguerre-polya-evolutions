import ISDE.Intertwiners.Boundary
import Mathlib.Analysis.Normed.Operator.Extend

/-! Extension of the Feller properties from the dense span of link
functions in the proof of Theorem 2.6 of arXiv:2408.00717v2. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory Topology ZeroAtInfty

namespace ISDE

variable {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S]

/-- Integration of a (C_0) test against a finite measure is a bounded
real-linear functional. -/
noncomputable def integralC0 (μ : Measure S) [IsFiniteMeasure μ] : C₀(S, ℝ) →L[ℝ] ℝ :=
  let T : C₀(S, ℝ) →ₗ[ℝ] ℝ :=
    { toFun f := ∫ x, f x ∂μ
      map_add' f g := integral_add (f.toBCF.integrable (μ := μ)) (g.toBCF.integrable (μ := μ))
      map_smul' c f := integral_smul c f }
  T.mkContinuous (μ.real univ) fun f => f.toBCF.norm_integral_le_mul_norm μ

@[simp]
theorem integralC0_apply (μ : Measure S) [IsFiniteMeasure μ] (f : C₀(S, ℝ)) :
    integralC0 μ f = ∫ x, f x ∂μ := rfl

theorem norm_integralC0_apply_le (μ : Measure S) [IsProbabilityMeasure μ] (f : C₀(S, ℝ)) :
    ‖integralC0 μ f‖ ≤ ‖f‖ :=
  f.toBCF.norm_integral_le_norm μ

private theorem continuous_c0Eval (x : S) : Continuous (fun f : C₀(S, ℝ) => f x) := by
  have h := (integralC0 (Measure.dirac x)).continuous
  convert h using 1
  funext f
  exact (integral_dirac' f x f.continuous.measurable.stronglyMeasurable).symm

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private noncomputable def c0OnSubmodule (κ : Kernel A S) [IsMarkovKernel κ]
    (D : Submodule ℝ C₀(S, ℝ))
    (h : ∀ f ∈ D, ∃ g : C₀(A, ℝ), ∀ a, g a = integralC0 (κ a) f) :
    D →ₗ[ℝ] C₀(A, ℝ) where
  toFun f := (h f f.property).choose
  map_add' f g := by
    ext a
    change (h (f + g) (f + g).property).choose a =
      (h f f.property).choose a + (h g g.property).choose a
    rw [(h (f + g) (f + g).property).choose_spec a, (h f f.property).choose_spec a,
      (h g g.property).choose_spec a]
    exact (integralC0 (κ a)).map_add f g
  map_smul' r f := by
    ext a
    change (h (r • f) (r • f).property).choose a = r • (h f f.property).choose a
    rw [(h (r • f) (r • f).property).choose_spec a, (h f f.property).choose_spec a]
    exact (integralC0 (κ a)).map_smul r f

private theorem c0OnSubmodule_apply (κ : Kernel A S) [IsMarkovKernel κ]
    (D : Submodule ℝ C₀(S, ℝ))
    (h : ∀ f ∈ D, ∃ g : C₀(A, ℝ), ∀ a, g a = integralC0 (κ a) f)
    (f : D) (a : A) :
    c0OnSubmodule κ D h f a = integralC0 (κ a) f :=
  (h f f.property).choose_spec a

set_option maxHeartbeats 1000000 in
/-- Extend the (C_0) mapping property from any dense linear subspace. -/
theorem preservesC0_of_dense (κ : Kernel A S) [IsMarkovKernel κ]
    (D : Submodule ℝ C₀(S, ℝ)) (hD : Dense (D : Set C₀(S, ℝ)))
    (h : ∀ f ∈ D, ∃ g : C₀(A, ℝ), ∀ a, g a = ∫ x, f x ∂κ a) :
    PreservesC0 κ := by
  have h' : ∀ f ∈ D, ∃ g : C₀(A, ℝ), ∀ a, g a = integralC0 (κ a) f := by
    simpa only [integralC0_apply] using h
  let T : D →ₗ[ℝ] C₀(A, ℝ) := c0OnSubmodule κ D h'
  have hTd (f : D) : ‖T f‖ ≤ ‖f‖ := by
    change ‖(T f).toBCF‖ ≤ ‖(f : C₀(S, ℝ)).toBCF‖
    refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).mpr fun a => ?_
    change ‖c0OnSubmodule κ D h' f a‖ ≤ ‖(f : C₀(S, ℝ))‖
    rw [c0OnSubmodule_apply κ D h']
    exact norm_integralC0_apply_le _ _
  have hT : LipschitzWith 1 (fun g : D => T g) := by
    refine LipschitzWith.of_dist_le_mul fun f g => ?_
    have hsub : T (f - g) = T f - T g := by
      ext a
      change c0OnSubmodule κ D h' (f - g) a =
        c0OnSubmodule κ D h' f a - c0OnSubmodule κ D h' g a
      simp only [c0OnSubmodule_apply κ D h']
      exact (integralC0 (κ a)).map_sub (f : C₀(S, ℝ)) (g : C₀(S, ℝ))
    rw [dist_eq_norm]
    change ‖T f - T g‖ ≤ (1 : ℝ) * dist (f : C₀(S, ℝ)) (g : C₀(S, ℝ))
    rw [← hsub, one_mul, dist_eq_norm]
    exact hTd (f - g)
  let U := hD.extend (fun g : D => T g)
  have hU : Continuous U := (hD.uniformContinuous_extend hT.uniformContinuous).continuous
  intro f
  refine ⟨U f, fun a => ?_⟩
  change U f a = integralC0 (κ a) f
  apply isClosed_property hD.denseRange_val
    (isClosed_eq ((continuous_c0Eval a).comp hU) (integralC0 (κ a)).continuous)
  intro g
  change hD.extend (fun g : D => T g) g a = integralC0 (κ a) g
  rw [hD.extend_of_ind hT.uniformContinuous g]
  exact c0OnSubmodule_apply κ D h' g a

/-- The other Feller condition is likewise determined by a dense subspace. -/
theorem isFeller_of_dense (P : MarkovSemigroup S) (D : Submodule ℝ C₀(S, ℝ))
    (hD : Dense (D : Set C₀(S, ℝ)))
    (hmap : ∀ t, PreservesC0 (P.kernel t))
    (hzero : ∀ f ∈ D, ∀ x, Tendsto (fun t => ∫ y, f y ∂P.kernel t x) (𝓝 0) (𝓝 (f x))) :
    IsFeller P := by
  refine ⟨hmap, fun f x => Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  have hf : f ∈ closure (D : Set C₀(S, ℝ)) := hD f
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.mp hf (ε / 3) (by linarith)
  rw [dist_eq_norm] at hfg
  have hu := Metric.tendsto_nhds.mp (hzero g hg x) (ε / 3) (by linarith)
  filter_upwards [hu] with t ht
  letI := P.markov t
  change dist (integralC0 (P.kernel t x) f) (f x) < ε
  change dist (integralC0 (P.kernel t x) g) (g x) < ε / 3 at ht
  have h₁ : dist (integralC0 (P.kernel t x) f) (integralC0 (P.kernel t x) g) < ε / 3 := by
    rw [dist_eq_norm, ← map_sub]
    exact (norm_integralC0_apply_le (P.kernel t x) (f - g)).trans_lt hfg
  have h₂ : dist (g x) (f x) < ε / 3 := by
    rw [dist_comm, dist_eq_norm]
    exact ((f - g).toBCF.norm_coe_le_norm x).trans_lt hfg
  have htriangle := (dist_triangle (integralC0 (P.kernel t x) f)
    (integralC0 (P.kernel t x) g) (f x)).trans
    (add_le_add_right (dist_triangle (integralC0 (P.kernel t x) g) (g x) (f x)) _)
  linarith

end ISDE
