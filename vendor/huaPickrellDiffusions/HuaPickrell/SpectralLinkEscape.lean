module

public import HuaPickrell.SpectralLinkFeller
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-! Non-atomic affine functionals in the simplex density chart. -/
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators
namespace HuaPickrell.SpectralLink
open OrbitalBeta.Draft LaguerreGeneral.Internal

/-- A nontrivial affine zero fibre is null for the actual simplex density measure. -/
theorem simplex_affine_zero_null (n : ℕ) (θ : ℝ)
    (A : (Fin n → ℝ) →ᵃ[ℝ] ℝ) (hA : ∃ u, A u ≠ 0) :
    simplexMeasureExpr n θ {u | A u = 0} = 0 := by
  let S : AffineSubspace ℝ (Fin n → ℝ) :=
    AffineSubspace.comap A (affineSpan ℝ ({0} : Set ℝ))
  have hset : (S : Set (Fin n → ℝ)) = {u | A u = 0} := by
    ext u
    change A u ∈ affineSpan ℝ ({0} : Set ℝ) ↔ A u = 0
    exact AffineSubspace.mem_affineSpan_singleton ℝ ℝ
  have hproper : S ≠ ⊤ := by
    intro h
    obtain ⟨u, hu⟩ := hA
    have hm : u ∈ S := by rw [h]; trivial
    change u ∈ (S : Set (Fin n → ℝ)) at hm
    rw [hset] at hm
    exact hu hm
  have hnull : (volume : Measure (Fin n → ℝ)) {u | A u = 0} = 0 := by
    rw [← hset]
    exact Measure.addHaar_affineSubspace volume S hproper
  exact (withDensity_absolutelyContinuous _ _)
    ((Measure.absolutelyContinuous_of_le Measure.restrict_le_self) hnull)

/-- A simplex-coordinate affine representation transfers its null zero fibre to
actual Dirichlet weights. No formal normalization of the weights is assumed. -/
theorem dirichlet_affine_zero_null (n : ℕ) (t : PositiveTheta)
    (F : (Fin (n + 1) → ℝ) → ℝ) (hF : Measurable F)
    (A : (Fin n → ℝ) →ᵃ[ℝ] ℝ)
    (hchart : ∀ u, F (simplexWeights n u) = A u) (hA : ∃ u, A u ≠ 0) :
    (dirichletWeights (n + 1) t) {w | F w = 0} = 0 := by
  rw [OrbitalBeta.Foundations.dirichletWeights_eq_map_simplexDensity]
  change (Measure.map (simplexWeights n) (simplexMeasureExpr n t.val)) (F ⁻¹' {0}) = 0
  rw [Measure.map_apply (OrbitalBeta.Foundations.continuous_simplexWeights_map n).measurable (hF (measurableSet_singleton 0))]
  change simplexMeasureExpr n t.val {u | F (simplexWeights n u) = 0} = 0
  simp_rw [hchart]
  exact simplex_affine_zero_null n t.val A hA

private def weightedSimplexAffine (n : ℕ) (c : Fin (n + 1) → ℝ) :
    (Fin n → ℝ) →ᵃ[ℝ] ℝ where
  toFun u := c (Fin.last n) + ∑ i, u i * (c i.castSucc - c (Fin.last n))
  linear :=
    { toFun := fun u => ∑ i, u i * (c i.castSucc - c (Fin.last n))
      map_add' := by intro u v; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro a u; simp [Finset.mul_sum, mul_assoc] }
  map_vadd' := by
    intro u v
    change c (Fin.last n) + (∑ i, (v i + u i) * (c i.castSucc - c (Fin.last n))) =
      (∑ i, v i * (c i.castSucc - c (Fin.last n))) +
        (c (Fin.last n) + ∑ i, u i * (c i.castSucc - c (Fin.last n)))
    simp only [add_mul, Finset.sum_add_distrib]
    ring

private lemma weightedSimplexAffine_chart (n : ℕ) (c : Fin (n + 1) → ℝ) (u : Fin n → ℝ) :
    (∑ i : Fin (n + 1), simplexWeights n u i * c i) = weightedSimplexAffine n c u := by
  rw [Fin.sum_univ_castSucc]
  simp only [simplexWeights_castSucc, simplexWeights_last]
  change (∑ i, u i * c i.castSucc) + (1 - ∑ i, u i) * c (Fin.last n) =
    c (Fin.last n) + ∑ i, u i * (c i.castSucc - c (Fin.last n))
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  ring

/-- A nonzero coefficient vector has an atomless Dirichlet weighted trace at zero.
Constant nonzero coefficient vectors are included: their zero fibre is empty. -/
theorem dirichlet_weighted_trace_zero_null (n : ℕ) (t : PositiveTheta)
    (c : Fin (n + 1) → ℝ) (hc : ∃ j, c j ≠ 0) :
    (dirichletWeights (n + 1) t) {w | (∑ j, w j * c j) = 0} = 0 := by
  apply dirichlet_affine_zero_null n t (fun w => ∑ j, w j * c j)
    (Finset.measurable_fun_sum _ fun j _ => (measurable_pi_apply j).mul_const _)
    (weightedSimplexAffine n c) (weightedSimplexAffine_chart n c)
  by_cases hl : c (Fin.last n) = 0
  · obtain ⟨j, hj⟩ := hc
    have hjl : j ≠ Fin.last n := by intro h; exact hj (h ▸ hl)
    obtain ⟨i, hi⟩ := Fin.eq_castSucc_of_ne_last hjl
    refine ⟨Pi.single i 1, ?_⟩
    simpa [weightedSimplexAffine, hl, Pi.single_apply, ite_mul, hi] using hj
  · refine ⟨0, ?_⟩
    simpa [weightedSimplexAffine] using hl

lemma residual_coefficients_nonzero (m : ℕ) (hm : 1 < m) (b : Fin m → ℝ)
    (hb : ∃ j, b j ≠ 0) : ∃ j, (∑ i, b i) - b j ≠ 0 := by
  by_contra h
  push Not at h
  have heq (j : Fin m) : b j = ∑ i, b i := (sub_eq_zero.mp (h j)).symm
  have hsum : (∑ i, b i) = (m : ℝ) * (∑ i, b i) := by
    calc
      _ = ∑ _i : Fin m, (∑ i, b i) := Finset.sum_congr rfl (fun i _ => heq i)
      _ = _ := by simp
  have hmc : (1 : ℝ) < m := by exact_mod_cast hm
  have hz : (∑ i, b i) = 0 := by nlinarith
  obtain ⟨j, hj⟩ := hb
  exact hj ((heq j).trans hz)

/-- Every nonzero upper direction, including constant nonzero rows, has zero
Dirichlet residual mass at zero. This is the atomic obstruction needed for escape. -/
theorem dirichletResidual_zero_null (k : ℕ) (x : Chamber (k + 2))
    (hx : ∃ i, x.val i ≠ 0) :
    (dirichletWeights (k + 2) thetaOne) {w | dirichletResidual x w = 0} = 0 := by
  let b : Fin (k + 2) → ℝ := fun i => x.val i.rev
  let c : Fin (k + 2) → ℝ := fun j => (∑ i, b i) - b j
  have hb : ∃ i, b i ≠ 0 := by
    obtain ⟨i, hi⟩ := hx
    exact ⟨i.rev, by simpa [b] using hi⟩
  have hc : ∃ j, c j ≠ 0 := residual_coefficients_nonzero (k + 2) (by omega) b hb
  have heq : dirichletResidual x =ᵐ[dirichletWeights (k + 2) thetaOne]
      (fun w => ∑ j, w j * c j) := by
    filter_upwards [OrbitalBeta.Foundations.dirichletWeights_ae_sum (by omega : 0 < k + 2) thetaOne] with w hw
    change (∑ i, b i) - (∑ i, w i * b i) = ∑ j, w j * ((∑ i, b i) - b j)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul]
  have hsets : {w | dirichletResidual x w = 0} =ᵐ[dirichletWeights (k + 2) thetaOne]
      {w | (∑ j, w j * c j) = 0} := by
    filter_upwards [heq] with w hw
    exact congrArg (· = 0) hw
  rw [measure_congr hsets]
  exact dirichlet_weighted_trace_zero_null (k + 1) thetaOne c hc

/-- The residual trace distribution itself has no atom at zero away from the zero row. -/
theorem dirichletResidual_map_singleton_zero (k : ℕ) (x : Chamber (k + 2))
    (hx : ∃ i, x.val i ≠ 0) :
    ((dirichletWeights (k + 2) thetaOne).map (dirichletResidual x)) {0} = 0 := by
  have hm : Measurable (dirichletResidual x) := by
    unfold dirichletResidual
    exact measurable_const.sub (Finset.measurable_fun_sum _ fun j _ =>
      (measurable_pi_apply j).mul_const _)
  rw [Measure.map_apply hm (measurableSet_singleton 0)]
  exact dirichletResidual_zero_null k x hx

/-- Consequently the actual closed-start adjacent link has no zero-trace atom
from any nonzero upper direction, which is the normalized-direction escape input. -/
theorem kernel_trace_zero_null (k : ℕ) (x : Chamber (k + 2))
    (hx : ∃ i, x.val i ≠ 0) : kernel k x {y | trace y = 0} = 0 := by
  have hm : Measurable (@trace (k + 1)) :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_subtype_val).measurable
  change kernel k x ((@trace (k + 1)) ⁻¹' {0}) = 0
  rw [← Measure.map_apply hm (measurableSet_singleton 0), map_trace]
  exact dirichletResidual_map_singleton_zero k x hx

end HuaPickrell.SpectralLink
