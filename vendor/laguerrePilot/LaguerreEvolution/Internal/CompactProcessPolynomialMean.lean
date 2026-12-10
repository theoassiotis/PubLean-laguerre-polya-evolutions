module

public import LaguerreEvolution.Internal.BoundedProcessExpectation
public import LaguerreEvolution.Internal.CompactPolynomialMoments
import Mathlib.Tactic

/-! Literal polynomial expectation functionals and actual compact-process time
interchange. Cube support supplies every bound and integrability input. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

noncomputable def cubePolynomialMean {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → Fin n → ℝ)
    (hXm : AEMeasurable X P) (hcube : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : Fin n → ℝ) 1) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ ω, MvPolynomial.eval (X ω) p ∂P
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable_polynomial_of_ae_unitCube n P X hXm hcube p)
      (integrable_polynomial_of_ae_unitCube n P X hXm hcube q)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

lemma cubePolynomialMean_apply {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (P : Measure Ω) [IsFiniteMeasure P] (X : Ω → Fin n → ℝ)
    (hXm : AEMeasurable X P) (hcube : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : Fin n → ℝ) 1)
    (p : MvPolynomial (Fin n) ℝ) :
    cubePolynomialMean n P X hXm hcube p = ∫ ω, MvPolynomial.eval (X ω) p ∂P := rfl

lemma compact_polynomial_expectation_time {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] (n : ℕ) (X : ℝ≥0 → Ω → Fin n → ℝ)
    (hXm : ∀ t, AEMeasurable (X t) P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => X t ω))
    (hcube : ∀ᵐ ω ∂P, ∀ t, X t ω ∈ Icc (0 : Fin n → ℝ) 1)
    (p : MvPolynomial (Fin n) ℝ) :
    Continuous (fun t => ∫ ω, MvPolynomial.eval (X t ω) p ∂P) ∧
      ∀ T : ℝ≥0, Integrable (fun ω => ∫ s in Ioc (0 : ℝ) (T : ℝ),
        MvPolynomial.eval (X s.toNNReal ω) p) P ∧
        (∫ ω, (∫ s in Ioc (0 : ℝ) (T : ℝ), MvPolynomial.eval (X s.toNNReal ω) p) ∂P) =
          ∫ s in Ioc (0 : ℝ) (T : ℝ), (∫ ω, MvPolynomial.eval (X s.toNNReal ω) p ∂P) := by
  obtain ⟨C, hC⟩ := polynomial_bound_on_unitCube n p
  let D : ℝ≥0 := ⟨|C|, abs_nonneg C⟩
  let H : ℝ≥0 → Ω → ℝ := fun t ω => MvPolynomial.eval (X t ω) p
  have hHm (t) : AEStronglyMeasurable (H t) P :=
    (p.continuous_eval.measurable.comp_aemeasurable (hXm t)).aestronglyMeasurable
  have hHc : ∀ᵐ ω ∂P, Continuous (fun t => H t ω) := hc.mono fun _ h => p.continuous_eval.comp h
  have hHb : ∀ᵐ ω ∂P, ∀ t, ‖H t ω‖ ≤ (D : ℝ) :=
    hcube.mono fun ω h t => (hC _ (h t)).trans (le_abs_self C)
  exact ⟨bounded_process_expectation_continuous H hHm hHc D hHb,
    fun T => bounded_process_time_expectation H hHm hHc D hHb T⟩

end LaguerreGeneral.Internal
