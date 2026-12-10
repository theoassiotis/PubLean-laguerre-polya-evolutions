module

public import LaguerreGeneral.Internal.DirichletIntegral
public import LaguerreGeneral.Internal.ResidueLaw
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory Set

namespace LaguerreGeneral.Internal

/-- All n+1 barycentric weights in the ordinary-coordinate simplex chart. -/
def simplexWeights (n : ℕ) (u : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc u (1 - ∑ i, u i)

@[simp]
lemma simplexWeights_castSucc (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    simplexWeights n u i.castSucc = u i := by
  simp only [simplexWeights, Fin.snoc_castSucc]

@[simp]
lemma simplexWeights_last (n : ℕ) (u : Fin n → ℝ) :
    simplexWeights n u (Fin.last n) = 1 - ∑ i, u i := by
  simp only [simplexWeights, Fin.snoc_last]

lemma simplexWeights_pos (n : ℕ) (u : Fin n → ℝ) (hu : u ∈ openWeightSimplex n)
    (j : Fin (n + 1)) : 0 < simplexWeights n u j := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simpa only [simplexWeights_last] using sub_pos.mpr hu.2
  · simpa only [simplexWeights_castSucc] using hu.1 i

lemma continuous_simplexWeights (n : ℕ) (j : Fin (n + 1)) :
    Continuous (fun u => simplexWeights n u j) := by
  refine Fin.lastCases ?_ (fun i => ?_) j
  · simp only [simplexWeights_last]
    fun_prop
  · simpa only [simplexWeights_castSucc] using continuous_apply i

lemma simplexWeights_residueChart (n : ℕ) (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (y : Fin n → ℝ) : simplexWeights n (residueChart n x y) = residueWeightExpr n x y := by
  funext j
  refine Fin.lastCases ?_ (fun i => ?_) j
  · have hsum := residueWeightExpr_sum n x hx y
    rw [Fin.sum_univ_castSucc] at hsum
    rw [simplexWeights_last]
    change 1 - ∑ i : Fin n, residueWeightExpr n x y i.castSucc = _
    linarith only [hsum]
  · rw [simplexWeights_castSucc]
    rfl

/-- A full barycentric monomial; its exponents include the omitted simplex coordinate. -/
noncomputable def simplexMonomial (n : ℕ) (k : Fin (n + 1) → ℕ) (u : Fin n → ℝ) : ℝ :=
  ∏ j, simplexWeights n u j ^ k j

/-- The explicit mixed-moment constant, with every Gamma factor and total shape retained. -/
noncomputable def dirichletMomentExpr (n : ℕ) (θ : ℝ) (k : Fin (n + 1) → ℕ) : ℝ :=
  (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
    (∏ j, Real.Gamma (θ + (k j : ℝ))) /
      Real.Gamma (θ * ((n : ℝ) + 1) + ∑ j, (k j : ℝ))

lemma dirichletMomentExpr_pos (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (k : Fin (n + 1) → ℕ) :
    0 < dirichletMomentExpr n θ k := by
  have ht : 0 < θ * ((n : ℝ) + 1) := mul_pos hθ (by positivity)
  exact div_pos (mul_pos
    (div_pos (Real.Gamma_pos_of_pos ht) (pow_pos (Real.Gamma_pos_of_pos hθ) _))
    (Finset.prod_pos (fun j _ => Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg hθ (Nat.cast_nonneg _)))))
    (Real.Gamma_pos_of_pos (add_pos_of_pos_of_nonneg ht
      (Finset.sum_nonneg (fun j _ => Nat.cast_nonneg _))))

lemma continuous_simplexMonomial (n : ℕ) (k : Fin (n + 1) → ℕ) :
    Continuous (simplexMonomial n k) := by
  apply continuous_finsetProd
  intro j _
  exact (continuous_simplexWeights n j).pow _

lemma simplexMeasureExpr_ae_mem (n : ℕ) (θ : ℝ) :
    ∀ᵐ u ∂simplexMeasureExpr n θ, u ∈ openWeightSimplex n := by
  exact (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (isOpen_openWeightSimplex n).measurableSet)

lemma simplexMonomial_nonneg (n : ℕ) (k : Fin (n + 1) → ℕ)
    (u : Fin n → ℝ) (hu : u ∈ openWeightSimplex n) : 0 ≤ simplexMonomial n k u :=
  Finset.prod_nonneg (fun j _ => pow_nonneg (simplexWeights_pos n u hu j).le _)

/-- Multiplying by a full barycentric monomial shifts each independent Dirichlet shape. -/
lemma simplexDensityExpr_mul_monomial (n : ℕ) (θ : ℝ) (k : Fin (n + 1) → ℕ)
    (u : Fin n → ℝ) (hu : u ∈ openWeightSimplex n) :
    simplexDensityExpr n θ u * simplexMonomial n k u =
      (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
        dirichletPowerWeight n (fun i => θ + (k i.castSucc : ℝ))
          (θ + (k (Fin.last n) : ℝ)) u := by
  have hpow (j : Fin (n + 1)) :
      (simplexWeights n u j) ^ (θ - 1) * (simplexWeights n u j) ^ k j =
        (simplexWeights n u j) ^ (θ + (k j : ℝ) - 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add (simplexWeights_pos n u hu j)]
    congr 1
    ring
  unfold simplexDensityExpr simplexMonomial dirichletPowerWeight
  rw [Fin.prod_univ_castSucc]
  simp only [simplexWeights, Fin.snoc_castSucc, Fin.snoc_last]
  have hinner : (∏ i : Fin n, (u i) ^ (θ - 1)) * (∏ i : Fin n, (u i) ^ k i.castSucc) =
      ∏ i : Fin n, (u i) ^ (θ + (k i.castSucc : ℝ) - 1) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [simplexWeights_castSucc] using hpow i.castSucc
  have hlast := hpow (Fin.last n)
  simp only [simplexWeights_last] at hlast
  calc
    _ = (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
        ((∏ i : Fin n, (u i) ^ (θ - 1)) * (∏ i : Fin n, (u i) ^ k i.castSucc)) *
        ((1 - ∑ i, u i) ^ (θ - 1) * (1 - ∑ i, u i) ^ k (Fin.last n)) := by ring
    _ = _ := by rw [hinner, hlast, mul_assoc]

/-- All full barycentric mixed moments of the explicit simplex density measure. -/
lemma lintegral_simplexMonomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (k : Fin (n + 1) → ℕ) :
    ∫⁻ u, ENNReal.ofReal (simplexMonomial n k u) ∂simplexMeasureExpr n θ =
      ENNReal.ofReal (dirichletMomentExpr n θ k) := by
  have hc : 0 ≤ Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1) :=
    (div_pos (Real.Gamma_pos_of_pos (mul_pos hθ (by positivity)))
      (pow_pos (Real.Gamma_pos_of_pos hθ) _)).le
  unfold simplexMeasureExpr
  rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_simplexDensityExpr n θ).ennreal_ofReal
    (continuous_simplexMonomial n k).measurable.ennreal_ofReal]
  have hpoint (u : Fin n → ℝ) (hu : u ∈ openWeightSimplex n) :
      (ENNReal.ofReal (simplexDensityExpr n θ u) * ENNReal.ofReal (simplexMonomial n k u)) =
        ENNReal.ofReal (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
          ENNReal.ofReal (dirichletPowerWeight n (fun i => θ + (k i.castSucc : ℝ))
            (θ + (k (Fin.last n) : ℝ)) u) := by
    rw [← ENNReal.ofReal_mul' (simplexMonomial_nonneg n k u hu),
      simplexDensityExpr_mul_monomial n θ k u hu, ENNReal.ofReal_mul hc]
  simp only [Pi.mul_apply]
  rw [setLIntegral_congr_fun (isOpen_openWeightSimplex n).measurableSet hpoint,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    dirichlet_power_integral n _ _
      (fun i => add_pos_of_pos_of_nonneg hθ (Nat.cast_nonneg _))
      (add_pos_of_pos_of_nonneg hθ (Nat.cast_nonneg _)), ← ENNReal.ofReal_mul hc]
  congr 1
  have hsum : (∑ i : Fin n, (θ + (k i.castSucc : ℝ))) + (θ + (k (Fin.last n) : ℝ)) =
      θ * ((n : ℝ) + 1) + ∑ j : Fin (n + 1), (k j : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Fin.sum_univ_castSucc]
    ring
  unfold dirichletMomentExpr
  rw [hsum, Fin.prod_univ_castSucc]
  ring

lemma integrable_simplexMonomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (k : Fin (n + 1) → ℕ) :
    Integrable (simplexMonomial n k) (simplexMeasureExpr n θ) := by
  have hnonneg : 0 ≤ᵐ[simplexMeasureExpr n θ] simplexMonomial n k :=
    (simplexMeasureExpr_ae_mem n θ).mono (fun u hu => simplexMonomial_nonneg n k u hu)
  refine ⟨(continuous_simplexMonomial n k).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal hnonneg, lintegral_simplexMonomial n θ hθ k]
  exact ENNReal.ofReal_lt_top

lemma integral_simplexMonomial (n : ℕ) (θ : ℝ) (hθ : 0 < θ) (k : Fin (n + 1) → ℕ) :
    ∫ u, simplexMonomial n k u ∂simplexMeasureExpr n θ = dirichletMomentExpr n θ k := by
  rw [integral_eq_lintegral_of_nonneg_ae
    ((simplexMeasureExpr_ae_mem n θ).mono (fun u hu => simplexMonomial_nonneg n k u hu))
    (continuous_simplexMonomial n k).aestronglyMeasurable,
    lintegral_simplexMonomial n θ hθ k, ENNReal.toReal_ofReal (dirichletMomentExpr_pos n θ hθ k).le]

/-- Permuting the full exponent tuple preserves the mixed moment. -/
lemma dirichletMomentExpr_perm (n : ℕ) (θ : ℝ) (k : Fin (n + 1) → ℕ)
    (e : Equiv.Perm (Fin (n + 1))) :
    dirichletMomentExpr n θ (k ∘ e) = dirichletMomentExpr n θ k := by
  unfold dirichletMomentExpr
  rw [show (∏ j : Fin (n + 1), Real.Gamma (θ + ((k ∘ e) j : ℝ))) =
      ∏ j : Fin (n + 1), Real.Gamma (θ + (k j : ℝ)) from Equiv.prod_comp e (fun j => Real.Gamma (θ + (k j : ℝ))),
    show (∑ j : Fin (n + 1), ((k ∘ e) j : ℝ)) = ∑ j : Fin (n + 1), (k j : ℝ) from Equiv.sum_comp e (fun j => (k j : ℝ))]

end LaguerreGeneral.Internal
