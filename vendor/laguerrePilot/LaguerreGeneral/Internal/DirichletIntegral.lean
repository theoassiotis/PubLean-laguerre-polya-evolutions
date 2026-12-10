module

public import LaguerreGeneral.Internal.SimplexIntegral
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace LaguerreGeneral.Internal

/-- Unnormalized Dirichlet powers with independent shape parameters in all coordinates. -/
noncomputable def dirichletPowerWeight (n : ℕ) (a : Fin n → ℝ) (b : ℝ)
    (u : Fin n → ℝ) : ℝ :=
  (∏ i, (u i) ^ (a i - 1)) * (1 - ∑ i, u i) ^ (b - 1)

lemma measurable_dirichletPowerWeight (n : ℕ) (a : Fin n → ℝ) (b : ℝ) :
    Measurable (dirichletPowerWeight n a b) := by
  unfold dirichletPowerWeight
  fun_prop

lemma dirichlet_slice_integral (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (u : Fin n → ℝ) :
    ∫⁻ t : ℝ, (openWeightSimplex (n + 1)).indicator
      (fun z => ENNReal.ofReal (dirichletPowerWeight (n + 1) a b z)) (Fin.cons t u) =
      ENNReal.ofReal (beta (a 0) b) * (openWeightSimplex n).indicator
        (fun u => ENNReal.ofReal (dirichletPowerWeight n (fun i => a i.succ) (a 0 + b) u)) u := by
  by_cases hu : u ∈ openWeightSimplex n
  · have hs : 0 < 1 - ∑ i, u i := sub_pos.mpr hu.2
    have hprod : 0 ≤ ∏ i : Fin n, (u i) ^ (a i.succ - 1) :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hu.1 i).le _)
    have hpoint (t : ℝ) : (openWeightSimplex (n + 1)).indicator
        (fun z => ENNReal.ofReal (dirichletPowerWeight (n + 1) a b z)) (Fin.cons t u) =
        (Ioo (0 : ℝ) (1 - ∑ i, u i)).indicator
          (fun t => ENNReal.ofReal (∏ i : Fin n, (u i) ^ (a i.succ - 1)) *
            ENNReal.ofReal (t ^ (a 0 - 1) * (1 - ∑ i, u i - t) ^ (b - 1))) t := by
      by_cases ht : t ∈ Ioo (0 : ℝ) (1 - ∑ i, u i)
      · rw [Set.indicator_of_mem ((mem_openWeightSimplex_cons n t u).mpr ⟨hu, ht⟩),
          Set.indicator_of_mem ht, ← ENNReal.ofReal_mul hprod]
        congr 1
        unfold dirichletPowerWeight
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [show 1 - (t + ∑ i, u i) = 1 - ∑ i, u i - t by ring]
        ring
      · rw [Set.indicator_of_notMem (fun h => ht ((mem_openWeightSimplex_cons n t u).mp h).2),
          Set.indicator_of_notMem ht]
    simp_rw [hpoint]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_scaled_beta_power (a 0) b _ (ha 0) hb hs, Set.indicator_of_mem hu,
      ← ENNReal.ofReal_mul hprod, ← ENNReal.ofReal_mul (beta_pos (ha 0) hb).le]
    congr 1
    unfold dirichletPowerWeight
    ring
  · have hpoint (t : ℝ) : (openWeightSimplex (n + 1)).indicator
        (fun z => ENNReal.ofReal (dirichletPowerWeight (n + 1) a b z)) (Fin.cons t u) = 0 :=
      Set.indicator_of_notMem (fun h => hu ((mem_openWeightSimplex_cons n t u).mp h).1) _
    simp_rw [hpoint]
    rw [lintegral_zero, Set.indicator_of_notMem hu, mul_zero]

lemma dirichlet_power_integral_recurrence (n : ℕ) (a : Fin (n + 1) → ℝ) (b : ℝ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    ∫⁻ u in openWeightSimplex (n + 1), ENNReal.ofReal (dirichletPowerWeight (n + 1) a b u) =
      ENNReal.ofReal (beta (a 0) b) *
        ∫⁻ u in openWeightSimplex n,
          ENNReal.ofReal (dirichletPowerWeight n (fun i => a i.succ) (a 0 + b) u) := by
  rw [← lintegral_indicator (isOpen_openWeightSimplex (n + 1)).measurableSet,
    lintegral_fin_cons n _
      ((measurable_dirichletPowerWeight (n + 1) a b).ennreal_ofReal.indicator
        (isOpen_openWeightSimplex (n + 1)).measurableSet)]
  simp_rw [dirichlet_slice_integral n a b ha hb]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator (isOpen_openWeightSimplex n).measurableSet]

/-- The general Dirichlet integral in n ordinary simplex coordinates, with all
n+1 shape parameters independent and strictly positive. -/
lemma dirichlet_power_integral (n : ℕ) (a : Fin n → ℝ) (b : ℝ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) :
    ∫⁻ u in openWeightSimplex n, ENNReal.ofReal (dirichletPowerWeight n a b u) =
      ENNReal.ofReal ((∏ i, Real.Gamma (a i)) * Real.Gamma b /
        Real.Gamma ((∑ i, a i) + b)) := by
  induction n generalizing b with
  | zero =>
    have hw : dirichletPowerWeight 0 a b = simplexPowerWeight 0 1 b := by
      funext u
      simp only [dirichletPowerWeight, simplexPowerWeight, Fin.prod_univ_zero,
        Fin.sum_univ_zero]
    rw [hw, simplex_power_integral 0 1 b zero_lt_one hb]
    simp only [Fin.prod_univ_zero, Fin.sum_univ_zero, pow_zero, Nat.cast_zero,
      zero_mul, zero_add]
  | succ n ih =>
    rw [dirichlet_power_integral_recurrence n a b ha hb,
      ih (fun i => a i.succ) (a 0 + b) (fun i => ha i.succ) (add_pos (ha 0) hb),
      ← ENNReal.ofReal_mul (beta_pos (ha 0) hb).le]
    congr 1
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsum : (∑ i : Fin n, a i.succ) + (a 0 + b) = a 0 + (∑ i : Fin n, a i.succ) + b := by ring
    rw [hsum]
    unfold beta
    field_simp [(Real.Gamma_pos_of_pos (add_pos (ha 0) hb)).ne']

end LaguerreGeneral.Internal
