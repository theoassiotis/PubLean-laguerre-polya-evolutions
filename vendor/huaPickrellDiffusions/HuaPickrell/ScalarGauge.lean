module

public import HuaPickrell.ScalarGaugeCoefficients
public import HuaPickrell.ScalarGaugeBridge
public import HuaPickrell.IntertwiningDensity
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-! Scalar Gaussian-bridge gauge densities for arXiv:1703.01813v3, §§4–5.
The additive Gaussian has variance (2t), the physical target coordinate
carries the inverse hyperbolic cosine Jacobian, and the reversible speed has
the same convention as the paper. `ScalarGauge.EndpointIdentification`
states the remaining identification with solutions of the actual SDE. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace HuaPickrell.ScalarGauge

universe u

/-- The heat density for the generator `d²/dy²`, with respect to Lebesgue measure. -/
def heatDensity (t : Time) (x y : ℝ) : ℝ := gaussianPDFReal x (2 * t) y

theorem heatDensity_formula (t : Time) (x y : ℝ) :
    heatDensity t x y =
      (Real.sqrt (4 * Real.pi * (t : ℝ)))⁻¹ *
        Real.exp (-(y - x) ^ 2 / (4 * (t : ℝ))) := by
  unfold heatDensity gaussianPDFReal
  push_cast
  rw [show (2 : ℝ) * Real.pi * (2 * (t : ℝ)) = 4 * Real.pi * (t : ℝ) by ring,
    show (2 : ℝ) * (2 * (t : ℝ)) = 4 * (t : ℝ) by ring]

theorem heatDensity_symm (t : Time) (x y : ℝ) :
    heatDensity t x y = heatDensity t y x := by
  rw [heatDensity_formula, heatDensity_formula, sub_sq_comm y x]

theorem heatDensity_pos {t : Time} (ht : 0 < t) (x y : ℝ) :
    0 < heatDensity t x y :=
  gaussianPDFReal_pos _ _ _ (mul_pos (by norm_num) ht).ne'

theorem continuous_heatDensity (t : Time) :
    Continuous (fun p : ℝ × ℝ => heatDensity t p.1 p.2) := by
  simp only [heatDensity_formula]
  have h := (continuous_snd.sub continuous_fst : Continuous fun p : ℝ × ℝ => p.2 - p.1)
  exact continuous_const.mul
    (Real.continuous_exp.comp ((h.pow 2).neg.div_const (4 * (t : ℝ))))

/-- The Lamperti-coordinate gauge density, with respect to Lebesgue measure. -/
def additiveDensity (c d : ℝ) (t : Time) (x y : ℝ) : ℝ :=
  Real.exp (primitive c d y - primitive c d x) * heatDensity t x y *
    bridgeExpectation (potential c d) t x y

/-- Gauge density with respect to Lebesgue measure in the original state space. -/
def density (c d : ℝ) : TransitionDensity := fun t x y =>
  additiveDensity c d t (Real.arsinh x) (Real.arsinh y) / Real.cosh (Real.arsinh y)

def primalDensity (s : ℂ) (n : ℕ) : TransitionDensity :=
  density (primalSlope s n) (primalIntercept s)

def dualDensity (s : ℂ) (n : ℕ) : TransitionDensity :=
  density (dualSlope s n) (dualIntercept s)

theorem density_sinh (c d : ℝ) (t : Time) (x y : ℝ) :
    density c d t (Real.sinh x) (Real.sinh y) = additiveDensity c d t x y / Real.cosh y := by
  simp only [density, Real.arsinh_sinh]

theorem continuous_additiveDensity (c d : ℝ) (t : Time) :
    Continuous (fun z : ℝ × ℝ => additiveDensity c d t z.1 z.2) := by
  unfold additiveDensity
  exact ((Real.continuous_exp.comp
    (((continuous_primitive c d).comp continuous_snd).sub
      ((continuous_primitive c d).comp continuous_fst))).mul
      (continuous_heatDensity t)).mul
    (continuous_bridgeExpectation _ (continuous_potential c d) (abs_potential_le c d) t)

theorem continuous_density (c d : ℝ) (t : Time) :
    Continuous (fun z : ℝ × ℝ => density c d t z.1 z.2) := by
  have h₁ := Real.continuous_arsinh.comp (continuous_fst : Continuous (Prod.fst : ℝ × ℝ → ℝ))
  have h₂ := Real.continuous_arsinh.comp (continuous_snd : Continuous (Prod.snd : ℝ × ℝ → ℝ))
  exact ((continuous_additiveDensity c d t).comp (h₁.prodMk h₂)).div
    (Real.continuous_cosh.comp h₂) (fun z => (Real.cosh_pos (Real.arsinh z.2)).ne')

theorem additiveDensity_pos (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    0 < additiveDensity c d t x y := by
  have h := (bridgeExpectation_bounds _ (continuous_potential c d)
    (abs_potential_le c d) t x y).1
  exact mul_pos (mul_pos (Real.exp_pos _) (heatDensity_pos ht x y)) ((Real.exp_pos _).trans_le h)

theorem density_pos (c d : ℝ) {t : Time} (ht : 0 < t) (x y : ℝ) :
    0 < density c d t x y :=
  div_pos (additiveDensity_pos c d ht _ _) (Real.cosh_pos _)

theorem hasDerivAt_arsinh_jacobian (x : ℝ) :
    HasDerivAt Real.arsinh (Real.cosh (Real.arsinh x))⁻¹ x := by
  rw [Real.cosh_arsinh]
  exact Real.hasDerivAt_arsinh x

/-- Exact Lebesgue change of variables for the positive-time physical density. -/
theorem map_additiveDensity_sinh (c d : ℝ) (t : Time) (x : ℝ) :
    ((volume : Measure ℝ).withDensity (fun y => ENNReal.ofReal
      (additiveDensity c d t (Real.arsinh x) y))).map Real.sinh =
      volume.withDensity (fun y => ENNReal.ofReal (density c d t x y)) := by
  ext S hS
  rw [Measure.map_apply Real.continuous_sinh.measurable hS,
    withDensity_apply _ (Real.continuous_sinh.measurable hS), withDensity_apply _ hS]
  have hpre : Real.sinh ⁻¹' S = Real.arsinh '' S := by
    ext y
    constructor
    · intro hy
      exact ⟨Real.sinh y, hy, Real.arsinh_sinh y⟩
    · rintro ⟨z, hz, rfl⟩
      exact show Real.sinh (Real.arsinh z) ∈ S by rwa [Real.sinh_arsinh]
  rw [hpre, lintegral_image_eq_lintegral_abs_deriv_mul hS
    (fun z _ => (hasDerivAt_arsinh_jacobian z).hasDerivWithinAt) Real.arsinh_strictMono.injective.injOn]
  congr 1
  funext y
  rw [abs_of_nonneg (inv_nonneg.mpr (Real.cosh_pos (Real.arsinh y)).le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.cosh_pos (Real.arsinh y)).le), density, div_eq_mul_inv, mul_comm]

private theorem additiveDensity_speed_balance (c d : ℝ) (t : Time) (x y : ℝ) :
    additiveDensity c d t x y * Real.exp (2 * primitive c d x) =
      additiveDensity c d t y x * Real.exp (2 * primitive c d y) := by
  unfold additiveDensity
  rw [heatDensity_symm t y x, bridgeExpectation_symm _ (continuous_potential c d)
    (abs_potential_le c d) t y x]
  have h : Real.exp (primitive c d y - primitive c d x) * Real.exp (2 * primitive c d x) =
      Real.exp (primitive c d x - primitive c d y) * Real.exp (2 * primitive c d y) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (primitive c d y - primitive c d x) * Real.exp (2 * primitive c d x)) *
        heatDensity t x y * bridgeExpectation (potential c d) t x y := by ring
    _ = _ := by rw [h]; ring

/-- Reversibility against the physical speed density. -/
theorem density_speed_balance (c d : ℝ) (t : Time) (x y : ℝ) :
    density c d t x y * affineSpeed c d x = density c d t y x * affineSpeed c d y := by
  obtain ⟨u, rfl⟩ := Real.sinh_surjective x
  obtain ⟨v, rfl⟩ := Real.sinh_surjective y
  simp only [density_sinh, affineSpeed_sinh]
  have hu := Real.cosh_pos u
  have hv := Real.cosh_pos v
  field_simp [hu.ne', hv.ne']
  exact additiveDensity_speed_balance c d t u v

theorem primalDensity_speed_balance (s : ℂ) (n : ℕ) (t : Time) (x y : ℝ) :
    speed s n x * primalDensity s n t x y = speed s n y * primalDensity s n t y x := by
  rw [mul_comm, mul_comm (speed s n y), ← affineSpeed_primal, ← affineSpeed_primal]
  exact density_speed_balance _ _ t x y

theorem dualDensity_speed_balance (s : ℂ) (n : ℕ) (t : Time) (x y : ℝ) :
    dualDensity s n t y x * dualSpeed s n y = dualDensity s n t x y * dualSpeed s n x := by
  rw [← affineSpeed_dual, ← affineSpeed_dual]
  exact density_speed_balance _ _ t y x

/-- The actual two Gaussian-bridge expressions satisfy the pointwise scalar Doob identity. -/
theorem primalDensity_doob_identity (s : ℂ) (n : ℕ) (t : Time) (x y : ℝ) :
    primalDensity s n t x y =
      Real.exp (-dualEigenvalue s n * (t : ℝ)) *
        (dualEigenfunction s n y / dualEigenfunction s n x) * dualDensity s (n + 1) t x y := by
  obtain ⟨u, rfl⟩ := Real.sinh_surjective x
  obtain ⟨v, rfl⟩ := Real.sinh_surjective y
  let P := primitive (primalSlope s n) (primalIntercept s)
  let Q := primitive (dualSlope s (n + 1)) (dualIntercept s)
  let VP := potential (primalSlope s n) (primalIntercept s)
  let VQ := potential (dualSlope s (n + 1)) (dualIntercept s)
  let a := dualEigenvalue s n
  have hV : VP = fun z => VQ z + a := by
    funext z
    have hz : VP z - VQ z = a := adjacentPotential_difference s n z
    change VP z = VQ z + a
    linarith only [hz]
  unfold primalDensity dualDensity
  simp only [density_sinh, eigenfunction_sinh]
  change (Real.exp (P v - P u) * heatDensity t u v * bridgeExpectation VP t u v) / Real.cosh v =
    Real.exp (-a * (t : ℝ)) * (Real.exp (P v - Q v) / Real.exp (P u - Q u)) *
      ((Real.exp (Q v - Q u) * heatDensity t u v * bridgeExpectation VQ t u v) / Real.cosh v)
  rw [hV, bridgeExpectation_add_const VQ (continuous_potential _ _) a t u v, ← Real.exp_sub]
  have hE : Real.exp (P v - P u) =
      Real.exp (P v - Q v - (P u - Q u)) * Real.exp (Q v - Q u) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hE]
  ring

theorem primalDensity_scalarDoob (s : ℂ) (n : ℕ) :
    ScalarDoobDensity s n (primalDensity s n) (dualDensity s (n + 1)) :=
  fun t _ x y => primalDensity_doob_identity s n t x y

/-- The remaining endpoint identification for affine scalar solutions.
This is the exact law with respect to physical Lebesgue measure, at every
positive time and on every supplied Brownian basis. -/
def EndpointIdentification : Prop :=
  ∀ (c d : ℝ) (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : BrownianBasis 1 Ω μ) (x : ℝ) (X : Time → Ω → ℝ),
    IsScalarSolution (fun z => c * z + d) D x X →
      ∀ t : Time, 0 < t →
        μ.map (X t) = volume.withDensity (fun y => ENNReal.ofReal (density c d t x y))

end HuaPickrell.ScalarGauge
