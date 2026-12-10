module

public import Mathlib.Probability.Distributions.Gaussian.Real

/-! The fourth centered moment of the actual real Gaussian law, including zero variance. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
namespace OrbitalBeta.Foundations

lemma memLp_four_sub_mean_gaussianReal (m : ℝ) (v : ℝ≥0) :
    MemLp (fun x : ℝ => x-m) 4 (gaussianReal m v) := by
  have h := (memLp_id_gaussianReal' (μ := m) (v := v) 4 (by norm_num)).sub (memLp_const m)
  change MemLp (fun x : ℝ => x-m) 4 (gaussianReal m v) at h
  exact h

private lemma iteratedDeriv_four_exp_quadratic (v : ℝ) :
    iteratedDeriv 4 (fun t : ℝ => Real.exp (v*t^2/2)) 0 = 3*v^2 := by
  let f0 : ℝ → ℝ := fun t => Real.exp (v*t^2/2)
  let f1 : ℝ → ℝ := fun t => v*t*Real.exp (v*t^2/2)
  let f2 : ℝ → ℝ := fun t => (v+v^2*t^2)*Real.exp (v*t^2/2)
  let f3 : ℝ → ℝ := fun t => (3*v^2*t+v^3*t^3)*Real.exp (v*t^2/2)
  have h0 (t : ℝ) : HasDerivAt f0 (f1 t) t := by
    have h := ((((hasDerivAt_id t).pow 2).const_mul v).div_const 2).exp
    convert h using 1 <;> first
    | (apply funext; intro s; dsimp [f0,f1])
    | (dsimp [f0,f1]; ring)
  have h1 (t : ℝ) : HasDerivAt f1 (f2 t) t := by
    have h := ((hasDerivAt_id t).const_mul v).mul (h0 t)
    convert h using 1 <;> first
    | (apply funext; intro s; dsimp [f0,f1,f2])
    | (dsimp [f0,f1,f2]; ring)
  have h2 (t : ℝ) : HasDerivAt f2 (f3 t) t := by
    have h := ((hasDerivAt_const t v).add
      (((hasDerivAt_id t).pow 2).const_mul (v^2))).mul (h0 t)
    convert h using 1 <;> first
    | (apply funext; intro s; dsimp [f0,f1,f2,f3])
    | (dsimp [f0,f1,f2,f3]; ring)
  have h3 (t : ℝ) : HasDerivAt f3
      ((3*v^2+6*v^3*t^2+v^4*t^4)*Real.exp (v*t^2/2)) t := by
    have h := (((hasDerivAt_id t).const_mul (3*v^2)).add
      (((hasDerivAt_id t).pow 3).const_mul (v^3))).mul (h0 t)
    convert h using 1 <;> first
    | (apply funext; intro s; dsimp [f0,f1,f3])
    | (dsimp [f0,f1,f3]; ring)
  have hd1 : deriv f0 = f1 := funext fun t => (h0 t).deriv
  have hd2 : deriv f1 = f2 := funext fun t => (h1 t).deriv
  have hd3 : deriv f2 = f3 := funext fun t => (h2 t).deriv
  have hi1 : iteratedDeriv 1 f0 = f1 := by rw [iteratedDeriv_one, hd1]
  have hi2 : iteratedDeriv 2 f0 = f2 := by
    change iteratedDeriv (1+1) f0 = f2
    rw [iteratedDeriv_succ, hi1, hd2]
  have hi3 : iteratedDeriv 3 f0 = f3 := by
    change iteratedDeriv (2+1) f0 = f3
    rw [iteratedDeriv_succ, hi2, hd3]
  change iteratedDeriv (3+1) f0 0 = _
  rw [iteratedDeriv_succ, hi3, (h3 0).deriv]
  simp

/-- The fourth moment of a centered real Gaussian, with no positive-variance assumption. -/
theorem integral_pow_four_gaussianReal_zero (v : ℝ≥0) :
    (∫ x : ℝ, x^4 ∂gaussianReal 0 v) = 3*(v:ℝ)^2 := by
  have h := iteratedDeriv_mgf_zero (X := id) (μ := gaussianReal 0 v) (by simp) 4
  have he : (∫ x : ℝ, x^4 ∂gaussianReal 0 v) =
      iteratedDeriv 4 (mgf id (gaussianReal 0 v)) 0 := by
    simpa only [Pi.pow_apply, id_eq] using h.symm
  rw [he, mgf_id_gaussianReal]
  simp only [zero_mul, zero_add]
  exact iteratedDeriv_four_exp_quadratic v

/-- The actual centered fourth moment, valid also for the Dirac law at zero variance. -/
theorem integral_sub_mean_pow_four_gaussianReal (m : ℝ) (v : ℝ≥0) :
    (∫ x : ℝ, (x-m)^4 ∂gaussianReal m v) = 3*(v:ℝ)^2 := by
  calc
    _ = ∫ y : ℝ, y^4 ∂(gaussianReal m v).map (fun x => x-m) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    _ = ∫ y : ℝ, y^4 ∂gaussianReal 0 v := by rw [gaussianReal_map_sub_const, sub_self]
    _ = _ := integral_pow_four_gaussianReal_zero v

end OrbitalBeta.Foundations
