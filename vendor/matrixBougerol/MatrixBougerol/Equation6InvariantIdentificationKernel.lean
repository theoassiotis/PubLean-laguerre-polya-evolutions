module

public import MatrixBougerol.Equation6InvariantIdentificationBasic





@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory Matrix
open scoped NNReal Topology Matrix.Norms.L2Operator BoundedContinuousFunction
open MatrixBougerol.Equation6InvariantIdentificationBasic

namespace MatrixBougerol.Equation6InvariantIdentificationKernel

variable {n Ω : Type*} [Fintype n] [DecidableEq n]
  {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

/-- The actual ambient-matrix limit identifies every invariant probability
of kernels whose actual Hermitian solution laws have that weak limit. -/
theorem invariant_eq_of_actual_kernel_matrix_limit
    (κ : ℝ≥0 → Kernel (selfAdjoint (Matrix n n ℂ)) (selfAdjoint (Matrix n n ℂ)))
    (hκ : ∀ t, IsMarkovKernel (κ t))
    (Y : selfAdjoint (Matrix n n ℂ) → ℝ≥0 → Ω → selfAdjoint (Matrix n n ℂ))
    (Z : Ω → Matrix n n ℂ) (hZH : ∀ ω, (Z ω).IsHermitian) (hZ : Measurable Z)
    (hκlaw : ∀ t x, κ t x = P.map (Y x t))
    (hDist : ∀ x, TendstoInDistribution (fun t ω => (Y x t ω : Matrix n n ℂ))
      atTop Z (fun _ => P) P)
    (π : Measure (selfAdjoint (Matrix n n ℂ))) [IsProbabilityMeasure π]
    (hinv : ∀ k : ℕ, (κ (k : ℝ≥0)).Invariant π) :
    π = P.map (fun ω => (⟨Z ω, (hZH ω).isSelfAdjoint⟩ : selfAdjoint (Matrix n n ℂ))) := by
  let := hκ
  let ZH : Ω → selfAdjoint (Matrix n n ℂ) := fun ω => ⟨Z ω, (hZH ω).isSelfAdjoint⟩
  apply invariant_eq_of_kernel_integral_tendsto (fun k : ℕ => κ (k : ℝ≥0)) π (P.map ZH) hinv
  intro x f
  have ht := integral_tendsto_of_hermitian_matrix_law (Y x) Z hZH hZ atTop (hDist x) f
  have hn := ht.comp (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ≥0)) atTop atTop)
  simpa only [Function.comp_def, hκlaw, ZH] using hn

end MatrixBougerol.Equation6InvariantIdentificationKernel
