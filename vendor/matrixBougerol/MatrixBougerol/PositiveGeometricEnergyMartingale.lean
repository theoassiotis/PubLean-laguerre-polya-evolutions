module

public import MatrixBougerol.PositiveGeometricEnergy
public import MatrixBougerol.ContinuousPredictableL2
public import MatrixBougerol.FiniteLinearItoAssembly
public import MatrixBougerol.MartingaleSublinear
public import LaguerreEvolution.Internal.ItoQuadraticEnergy
public import Mathlib.Algebra.Order.Chebyshev

/-! Actual bounded canonical integrals form a continuous true martingale
with linear second moment. This supplies the log-energy strong-law input. -/

@[expose] public section

open Set Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology ProbabilityTheory
open LaguerreGeneral.Internal
open MatrixBougerol.ContinuousPredictableL2 MatrixBougerol.FiniteLinearItoAssembly

namespace MatrixBougerol.PositiveGeometricEnergy

variable {Ω α : Type*} {mΩ : MeasurableSpace Ω} [Fintype α]
  {P : Measure Ω} [IsProbabilityMeasure P]

/-- A finite literal sum of actual bounded canonical integrals is a true
continuous L² martingale with an explicit linear second-moment estimate.
Distinct-driver independence is unnecessary for this rough estimate. -/
theorem bounded_canonical_sum_spec
    (B : α → ℝ≥0 → Ω → ℝ) (hB : ∀ j, IsBrownianReal (B j) P)
    (ℱ : Filtration ℝ≥0 mΩ) (hBa : ∀ j, StronglyAdapted ℱ (B j))
    (hind : ∀ j s t, s ≤ t → Indep
      (MeasurableSpace.comap (fun ω => B j t ω-B j s ω) inferInstance) (ℱ s) P)
    (L : α → ℝ≥0 → Ω → ℝ) (hLa : ∀ j, StronglyAdapted ℱ (L j))
    (hLc : ∀ j, ∀ᵐ ω ∂P, Continuous (fun t => L j t ω))
    (C : ℝ≥0) (hLb : ∀ᵐ ω ∂P, ∀ t j, ‖L j t ω‖ ≤ (C:ℝ)) :
    let U := fun t ω => ∑ j, continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j) t ω
    StronglyAdapted ℱ U ∧ Martingale U ℱ P ∧
      (∀ᵐ ω ∂P, Continuous (fun t => U t ω)) ∧ (∀ t, MemLp (U t) 2 P) ∧
      (∀ t, (∫ ω, U t ω^2 ∂P) ≤ (C:ℝ)^2*(Fintype.card α:ℝ)^2*(t:ℝ)) := by
  dsimp only
  let I := fun j => continuousLocalIto (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j)
  have hH j t : MemLp (horizonIntegrand (L j) t) 2 (volume.prod P) :=
    horizonIntegrand_memLp_two ℱ _ (hLa j) (hLc j) C t (hLb.mono fun _ h t => h t j)
  have hIm j := continuousLocalIto_martingale_of_memLp (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j) (hH j)
  have hIc j := (continuousLocalIto_spec (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j)).2.1
  have hI2 j t := continuousLocalIto_memLp_of_memLp (hB j) ℱ (hBa j) (hind j) (L j) (hLa j) (hLc j) t (hH j t)
  have hIE j t : (∫ ω, I j t ω^2 ∂P) ≤ (C:ℝ)^2*(t:ℝ) := by
    let G := continuousPredictableL2Input ℱ (L j) (hLa j) (hLc j) t (hH j t)
    calc
      _ = ∫ ω, itoTerminalIsometry (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j) G ω^2 ∂P :=
        integral_congr_ae ((continuousLocalIto_terminal_of_memLp (hB j) ℱ (hBa j) (hind j)
          (L j) (hLa j) (hLc j) t (hH j t)).mono fun _ h => congrArg (fun x : ℝ => x^2) h)
      _ ≤ _ := bounded_cutoff_terminal_energy_le (hB j).toIsPreBrownianReal ℱ (hBa j) (hind j)
        (L j) C t (hLb.mono fun _ h t => h t j) G (continuousPredictableL2Input_coeFn ℱ (L j) (hLa j) (hLc j) t (hH j t))
  have hU := finite_linear_process_properties ℱ (fun _ : α => (1:ℝ)) I hIm hIc hI2
  have hf : finiteLinearProcess (fun _ : α => (1:ℝ)) I = fun t ω => ∑ j, I j t ω := by
    funext t ω
    simp only [finiteLinearProcess, one_mul]
  rw [hf] at hU
  refine ⟨hU.1,hU.2.1,hU.2.2.1,hU.2.2.2,?_⟩
  intro t
  have hi := integrable_finsetSum Finset.univ (fun j _ => (hI2 j t).integrable_sq)
  calc
    _ ≤ ∫ ω, (Fintype.card α:ℝ)*(∑ j, I j t ω^2) ∂P := by
      apply integral_mono_ae (hU.2.2.2 t).integrable_sq (hi.const_mul _)
      exact Eventually.of_forall fun ω => by
        simpa only [Finset.card_univ] using
          (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => I j t ω))
    _ = (Fintype.card α:ℝ)*(∑ j, ∫ ω, I j t ω^2 ∂P) := by
      rw [integral_const_mul, integral_finsetSum _ (fun j _ => (hI2 j t).integrable_sq)]
    _ ≤ (Fintype.card α:ℝ)*(∑ _j : α, (C:ℝ)^2*(t:ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hIE j t) (Nat.cast_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

end MatrixBougerol.PositiveGeometricEnergy
