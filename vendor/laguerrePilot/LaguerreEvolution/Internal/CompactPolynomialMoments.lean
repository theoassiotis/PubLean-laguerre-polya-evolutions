module

public import LaguerreEvolution.Internal.PolynomialCoordinates
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic

/-! Actual polynomial integrals on the unit cube. No diffusion or transition
kernel is chosen or postulated in this module. -/

@[expose] public section

open Set MeasureTheory MvPolynomial

namespace LaguerreGeneral.Internal

lemma polynomial_bound_on_unitCube (n : ℕ) (p : MvPolynomial (Fin n) ℝ) :
    ∃ C : ℝ, ∀ x ∈ Icc (0 : Fin n → ℝ) 1, ‖MvPolynomial.eval x p‖ ≤ C := by
  exact isCompact_Icc.exists_bound_of_continuousOn p.continuous_eval.continuousOn

lemma integrable_eval_of_ae_unitCube (n : ℕ) (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : Fin n → ℝ) 1) (p : MvPolynomial (Fin n) ℝ) :
    Integrable (fun x => MvPolynomial.eval x p) μ := by
  obtain ⟨C, hC⟩ := polynomial_bound_on_unitCube n p
  exact (integrable_const C).mono' p.continuous_eval.aestronglyMeasurable
    (hμ.mono fun x hx => hC x hx)

lemma integrable_polynomial_of_ae_unitCube {Ω : Type*} [MeasurableSpace Ω]
    (n : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → Fin n → ℝ)
    (hX : AEMeasurable X μ) (hcube : ∀ᵐ ω ∂μ, X ω ∈ Icc (0 : Fin n → ℝ) 1)
    (p : MvPolynomial (Fin n) ℝ) : Integrable (fun ω => MvPolynomial.eval (X ω) p) μ := by
  obtain ⟨C, hC⟩ := polynomial_bound_on_unitCube n p
  exact (integrable_const C).mono'
    (p.continuous_eval.measurable.comp_aemeasurable hX).aestronglyMeasurable
    (hcube.mono fun ω hω => hC (X ω) hω)

/-- The linear functional given by the actual polynomial integral against a
finite measure concentrated on the unit cube. -/
noncomputable def unitCubePolynomialExpectation (n : ℕ) (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : Fin n → ℝ) 1) :
    MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ where
  toFun p := ∫ x, MvPolynomial.eval x p ∂μ
  map_add' p q := by
    simp only [map_add]
    exact integral_add (integrable_eval_of_ae_unitCube n μ hμ p)
      (integrable_eval_of_ae_unitCube n μ hμ q)
  map_smul' c p := by
    simp only [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C,
      RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul c _

lemma unitCubePolynomialExpectation_apply (n : ℕ) (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : Fin n → ℝ) 1)
    (p : MvPolynomial (Fin n) ℝ) :
    unitCubePolynomialExpectation n μ hμ p = ∫ x, MvPolynomial.eval x p ∂μ := rfl

lemma unitCubePolynomialExpectation_C (n : ℕ) (μ : Measure (Fin n → ℝ))
    [IsProbabilityMeasure μ] (hμ : ∀ᵐ x ∂μ, x ∈ Icc (0 : Fin n → ℝ) 1) (c : ℝ) :
    unitCubePolynomialExpectation n μ hμ (MvPolynomial.C c) = c := by
  simp only [unitCubePolynomialExpectation_apply, MvPolynomial.eval_C, integral_const,
    probReal_univ, one_smul]

lemma unitCube_ae_dirac (n : ℕ) (x : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    ∀ᵐ y ∂Measure.dirac x, y ∈ Icc (0 : Fin n → ℝ) 1 :=
  (mem_ae_dirac_iff measurableSet_Icc).mpr hx

set_option backward.isDefEq.respectTransparency false in
lemma unitCubePolynomialExpectation_dirac (n : ℕ) (x : Fin n → ℝ)
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) (p : MvPolynomial (Fin n) ℝ) :
    unitCubePolynomialExpectation n (Measure.dirac x)
      (unitCube_ae_dirac n x hx) p = MvPolynomial.eval x p := by
  change (∫ y, MvPolynomial.eval y p ∂Measure.dirac x) = MvPolynomial.eval x p
  exact integral_dirac _ _

end LaguerreGeneral.Internal
