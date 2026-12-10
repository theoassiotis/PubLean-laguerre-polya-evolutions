module

public import HuaPickrell.ScalarGaugeGaussianComparison
public import HuaPickrell.ScalarGaugeConsequences
public import InterlacingDiffusions.Kernel.Doob
import Mathlib.Tactic

/-! A one-step lower bound by the product Brownian kernel in Lamperti coordinates. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal ENNReal ProbabilityTheory Topology

namespace HuaPickrell.ScalarGauge

variable {n : ℕ}

noncomputable def comparisonWeight (c d : ℝ) (z : Fin n → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (∑ i, primitive c d (Real.arsinh (z i))))

noncomputable def comparisonRate (n : ℕ) (c d : ℝ) (t : Time) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(n : ℝ) * (t : ℝ) * potentialBound c d))

theorem comparisonWeight_measurable (c d : ℝ) : Measurable (comparisonWeight (n := n) c d) := by
  unfold comparisonWeight
  apply Measurable.ennreal_ofReal
  apply Real.continuous_exp.measurable.comp
  exact Finset.measurable_sum _ fun i _ =>
    (continuous_primitive c d).measurable.comp (Real.continuous_arsinh.measurable.comp (measurable_pi_apply i))

theorem comparisonWeight_ne_zero (c d : ℝ) (z : Fin n → ℝ) :
    comparisonWeight c d z ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

theorem comparisonWeight_ne_top (c d : ℝ) (z : Fin n → ℝ) :
    comparisonWeight c d z ≠ ∞ := ENNReal.ofReal_ne_top

theorem comparisonRate_zero (c d : ℝ) : comparisonRate n c d 0 = 1 := by
  simp [comparisonRate]

theorem comparisonRate_add (c d : ℝ) (t u : Time) :
    comparisonRate n c d (t + u) = comparisonRate n c d u * comparisonRate n c d t := by
  unfold comparisonRate
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
  congr 2
  simp only [NNReal.coe_add]
  ring

theorem comparisonRate_ne_top (c d : ℝ) (t : Time) :
    comparisonRate n c d t ≠ ∞ := ENNReal.ofReal_ne_top

theorem comparisonFactor_eq (c d : ℝ) (t : Time) (x y : Fin n → ℝ) :
    comparisonRate n c d t * comparisonWeight c d y / comparisonWeight c d x =
      ENNReal.ofReal (Real.exp ((∑ i, primitive c d (Real.arsinh (y i))) -
        (∑ i, primitive c d (Real.arsinh (x i))) - (n : ℝ) * (t : ℝ) * potentialBound c d)) := by
  unfold comparisonRate comparisonWeight
  rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← ENNReal.ofReal_div_of_pos (Real.exp_pos _),
    ← Real.exp_add, ← Real.exp_sub]
  congr 2
  ring

/-- Actual joint scalar transition density before killing. -/
theorem productKernel_eq_withDensity (c d : ℝ) {t : Time} (ht : 0 < t) (x : Fin n → ℝ) :
    (ProductScalar.semigroup n c d).kernel t x =
      (volume : Measure (Fin n → ℝ)).withDensity
        (fun y => ENNReal.ofReal (∏ i, density c d t (x i) (y i))) := by
  rw [ProductScalar.semigroup_apply_eq_pi]
  have h (i : Fin n) := affine_kernel_eq_density c d t ht (x i)
  exact (congrArg Measure.pi (funext h)).trans
    (KilledProductLaw.pi_withDensity (fun i => density c d t (x i))
      (fun i => integrable_density c d ht (x i)) (fun i y => (density_pos c d ht (x i) y).le))

set_option backward.isDefEq.respectTransparency false in
/-- The Brownian product transition, weighted by the ratio of the endpoint
gauges and a time exponential, is dominated by the actual affine product transition. -/
theorem weighted_productKernel_le (c d : ℝ) (t : Time) (x : Fin n → ℝ) :
    letI : IsMarkovKernel ((ProductScalar.semigroup n 1 0).kernel t) :=
      (ProductScalar.semigroup n 1 0).isMarkov t
    InterlacingDiffusions.weightedKernel ((ProductScalar.semigroup n 1 0).kernel t)
      (comparisonRate n c d t) (comparisonWeight c d) (comparisonWeight c d) x ≤
      (ProductScalar.semigroup n c d).kernel t x := by
  let Q := ProductScalar.semigroup n 1 0
  let P := ProductScalar.semigroup n c d
  let : IsMarkovKernel (Q.kernel t) := Q.isMarkov t
  let w := comparisonWeight (n := n) c d
  let r := comparisonRate n c d t
  have hw : Measurable w := comparisonWeight_measurable c d
  have hrw : Measurable (Function.uncurry (fun a b => r * w b / w a)) :=
    InterlacingDiffusions.measurable_weight hw hw r
  change (Q.kernel t).withDensity (fun a b => r * w b / w a) x ≤ P.kernel t x
  rw [Kernel.withDensity_apply _ hrw]
  by_cases ht : t = 0
  · subst t
    simp only [Q.zero, P.zero, Kernel.id_apply]
    apply Measure.le_iff.mpr
    intro S hS
    rw [withDensity_apply _ hS, ← lintegral_indicator hS, lintegral_dirac]
    · by_cases hx : x ∈ S
      · simp [hx, r, comparisonRate_zero, ENNReal.div_self
          (comparisonWeight_ne_zero c d x) (comparisonWeight_ne_top c d x), w]
      · simp [hx]
  have ht' := pos_of_ne_zero ht
  rw [productKernel_eq_withDensity 1 0 ht' x, productKernel_eq_withDensity c d ht' x]
  have hu (j : Fin n) : Measurable (fun y : Fin n → ℝ => density 1 0 t (x j) (y j)) := by
    change Measurable ((fun q : ℝ × ℝ => density 1 0 t q.1 q.2) ∘ (fun y : Fin n → ℝ => (x j, y j)))
    exact (continuous_density 1 0 t).measurable.comp (measurable_const.prodMk (measurable_pi_apply j))
  have hProd : Measurable (fun y : Fin n → ℝ => ENNReal.ofReal (∏ i, density 1 0 t (x i) (y i))) :=
    (Finset.measurable_prod _ fun i _ => hu i).ennreal_ofReal
  have hW : Measurable (fun y => r * w y / w x) := (measurable_const.mul hw).div_const _
  rw [← withDensity_mul _ hProd hW]
  apply withDensity_mono
  filter_upwards with y
  change ENNReal.ofReal (∏ i, density 1 0 t (x i) (y i)) *
    (comparisonRate n c d t * comparisonWeight c d y / comparisonWeight c d x) ≤ _
  rw [comparisonFactor_eq, mul_comm, ← ENNReal.ofReal_mul (Real.exp_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (product_density_lower_gaussian c d ht' x y)

end HuaPickrell.ScalarGauge
