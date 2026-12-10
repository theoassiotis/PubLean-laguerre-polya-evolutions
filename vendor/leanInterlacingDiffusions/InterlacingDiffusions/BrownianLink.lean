module

public import InterlacingDiffusions.Geometry
public import InterlacingDiffusions.Algebra.VandermondeIntegral
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic

/-! The normalized Brownian interlacing link of Proposition 3.2 (p22),
arXiv:1607.07182v3. This file makes no stochastic transition-law assertion. -/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace InterlacingDiffusions

theorem integral_vandermonde_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    (∫ y in fibre x, vandermonde y) = vandermonde x / (n.factorial : ℝ) := by
  rw [integral_vandermonde_fibre_eq_det x (lower_le_upper hx.monotone), det_integratedPowers]

theorem integrableOn_brownianDensity {n : ℕ} (x : Fin (n + 1) → ℝ) :
    IntegrableOn (brownianDensity x) (fibre x) volume := by
  exact ((integrableOn_vandermonde_fibre x).const_mul (n.factorial : ℝ)).div_const _

theorem integral_brownianDensity {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    (∫ y in fibre x, brownianDensity x y) = 1 := by
  simp_rw [brownianDensity]
  rw [integral_div, integral_const_mul, integral_vandermonde_fibre x hx]
  have hv : vandermonde x ≠ 0 := ne_of_gt (vandermonde_pos hx)
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  field_simp

/-- For the source's compatible Brownian scale s(x)=x, the dual speed weight is one. -/
theorem weightedNormalizer_brownian {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    weightedNormalizer (fun _ => 1) (fun y : Fin n → ℝ => ENNReal.ofReal (vandermonde y)) x =
      ENNReal.ofReal (vandermonde x / (n.factorial : ℝ)) := by
  simp only [weightedNormalizer, Finset.prod_const_one, one_mul]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_vandermonde_fibre x),
    integral_vandermonde_fibre x hx]
  filter_upwards [ae_restrict_mem (measurableSet_fibre x)] with y hy
  exact vandermonde_nonneg (monotone_of_mem_fibre hx.monotone hy)

theorem admissibleUnequalLink_brownian (n : ℕ) :
    AdmissibleUnequalLink (fun _ => 1)
      (fun y : Fin n → ℝ => ENNReal.ofReal (vandermonde y)) := by
  intro x hx
  rw [weightedNormalizer_brownian x hx]
  constructor
  · exact ENNReal.ofReal_pos.mpr (div_pos (vandermonde_pos hx) (by positivity))
  · exact ENNReal.ofReal_lt_top

/-- A concrete probability law on the Y fibre, initially for strict X. -/
def brownianMeasure {n : ℕ} (x : Fin (n + 1) → ℝ) : Measure (Fin n → ℝ) :=
  (volume.restrict (fibre x)).withDensity (fun y => ENNReal.ofReal (brownianDensity x y))

theorem brownianMeasure_univ {n : ℕ} (x : Fin (n + 1) → ℝ) (hx : StrictMono x) :
    brownianMeasure x univ = 1 := by
  rw [brownianMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hnn : 0 ≤ᵐ[volume.restrict (fibre x)] brownianDensity x := by
    filter_upwards [ae_restrict_mem (measurableSet_fibre x)] with y hy
    exact brownianDensity_nonneg hx hy
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_brownianDensity x) hnn,
    integral_brownianDensity x hx, ENNReal.ofReal_one]

theorem isProbabilityMeasure_brownianMeasure {n : ℕ} (x : Fin (n + 1) → ℝ)
    (hx : StrictMono x) : IsProbabilityMeasure (brownianMeasure x) :=
  ⟨brownianMeasure_univ x hx⟩

theorem brownianMeasure_fibre_compl {n : ℕ} (x : Fin (n + 1) → ℝ) :
    brownianMeasure x (fibre x)ᶜ = 0 := by
  apply withDensity_absolutelyContinuous _ _
  simp [Measure.restrict_apply, measurableSet_fibre]

/-- The strict top-level state space used in Proposition 3.2. -/
abbrev StrictX (n : ℕ) := {x : Fin (n + 1) → ℝ // StrictMono x}

private def fibreGraph (n : ℕ) : Set ((Fin (n + 1) → ℝ) × (Fin n → ℝ)) :=
  {p | p.2 ∈ fibre p.1}

private theorem measurableSet_fibreGraph (n : ℕ) : MeasurableSet (fibreGraph n) := by
  have : fibreGraph n = ⋂ i : Fin n,
      {p | p.1 i.castSucc ≤ p.2 i} ∩ {p | p.2 i ≤ p.1 i.succ} := by
    ext p
    simp [fibreGraph, mem_fibre_iff, unequalInterlaces, lower, upper]
  rw [this]
  apply MeasurableSet.iInter
  intro i
  apply MeasurableSet.inter <;> exact measurableSet_le (by fun_prop) (by fun_prop)

theorem measurable_brownianDensity (n : ℕ) :
    Measurable (Function.uncurry (brownianDensity (n := n))) := by
  change Measurable (fun p : (Fin (n + 1) → ℝ) × (Fin n → ℝ) =>
    (n.factorial : ℝ) * vandermonde p.2 / vandermonde p.1)
  exact (measurable_const.mul (continuous_vandermonde.measurable.comp measurable_snd)).div
    (continuous_vandermonde.measurable.comp measurable_fst)

theorem measurable_brownianWeight (n : ℕ) :
    Measurable (Function.uncurry (brownianWeight (n := n))) := by
  have heq : Function.uncurry (brownianWeight (n := n)) =
      (fibreGraph n).indicator (Function.uncurry brownianDensity) := rfl
  rw [heq]
  exact (measurable_brownianDensity n).indicator (measurableSet_fibreGraph n)

/-- Actual measurable Y-link kernel with the printed n! density, zero off the fibre. -/
def brownianKernel (n : ℕ) : Kernel (StrictX n) (Fin n → ℝ) :=
  Kernel.withDensity (Kernel.const (StrictX n) volume)
    (fun x y => ENNReal.ofReal (brownianWeight x.val y))

private theorem measurable_brownianKernel_density (n : ℕ) :
    Measurable (Function.uncurry
      (fun (x : StrictX n) y => ENNReal.ofReal (brownianWeight x.val y))) := by
  apply Measurable.ennreal_ofReal
  exact (measurable_brownianWeight n).comp
    ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd)

theorem brownianKernel_apply (n : ℕ) (x : StrictX n) :
    brownianKernel n x = brownianMeasure x.val := by
  rw [brownianKernel, Kernel.withDensity_apply _ (measurable_brownianKernel_density n)]
  change volume.withDensity (fun y => ENNReal.ofReal (brownianWeight x.val y)) = _
  have heq : (fun y => ENNReal.ofReal (brownianWeight x.val y)) =
      (fibre x.val).indicator (fun y => ENNReal.ofReal (brownianDensity x.val y)) := by
    ext y
    by_cases hy : y ∈ fibre x.val <;> simp [brownianWeight, hy]
  rw [heq, withDensity_indicator (measurableSet_fibre x.val)]
  rfl

instance isMarkovKernel_brownianKernel (n : ℕ) : IsMarkovKernel (brownianKernel n) := by
  constructor
  intro x
  rw [brownianKernel_apply]
  exact isProbabilityMeasure_brownianMeasure x.val x.property

theorem brownianKernel_fibre_compl (n : ℕ) (x : StrictX n) :
    brownianKernel n x (fibre x.val)ᶜ = 0 := by
  rw [brownianKernel_apply]
  exact brownianMeasure_fibre_compl x.val

end InterlacingDiffusions
