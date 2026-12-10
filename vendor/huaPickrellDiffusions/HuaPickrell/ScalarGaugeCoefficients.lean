module

public import HuaPickrell.DualGenerator
public import HuaPickrell.ScalarSiegmund
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic

/-! The Lamperti drift, half primitive and gauge potential for the affine scalar
coefficients of arXiv:1703.01813v3, §§4–5. The additive noise coefficient is
`√2`, so the gauge potential is `β²/4 + β'/2`. -/

@[expose] public section

noncomputable section

open scoped NNReal

namespace HuaPickrell.ScalarGauge

/-- The drift of the unit-generator-coefficient Lamperti diffusion. -/
def beta (c d y : ℝ) : ℝ := ((c - 1) * Real.sinh y + d) / Real.cosh y

/-- The half primitive of `beta`, with value zero at the origin. -/
def primitive (c d y : ℝ) : ℝ :=
  (c - 1) / 2 * Real.log (Real.cosh y) + d / 2 * Real.arctan (Real.sinh y)

def betaDerivative (c d y : ℝ) : ℝ :=
  ((c - 1) - d * Real.sinh y) / Real.cosh y ^ 2

/-- The Schrödinger potential for the conjugated heat equation. -/
def potential (c d y : ℝ) : ℝ := beta c d y ^ 2 / 4 + betaDerivative c d y / 2

def driftBound (c d : ℝ) : ℝ := |c - 1| + |d|

def potentialBound (c d : ℝ) : ℝ := driftBound c d ^ 2 / 4 + driftBound c d / 2

def primalSlope (s : ℂ) (n : ℕ) : ℝ := 2 - 2 * (n : ℝ) - 2 * s.re

def primalIntercept (s : ℂ) : ℝ := 2 * s.im

def dualSlope (s : ℂ) (n : ℕ) : ℝ := 2 * (n : ℝ) + 2 * s.re

def dualIntercept (s : ℂ) : ℝ := -2 * s.im

theorem beta_eq_tanh (c d y : ℝ) :
    beta c d y = (c - 1) * Real.tanh y + d / Real.cosh y := by
  rw [beta, Real.tanh_eq_sinh_div_cosh, add_div, mul_div_assoc]

theorem lampertiDrift_affine (c d : ℝ) :
    ScalarSiegmund.lampertiDrift (fun x => c * x + d) = beta c d := by
  funext y
  unfold ScalarSiegmund.lampertiDrift beta
  congr 1
  ring

theorem lampertiDrift_primal (s : ℂ) (n : ℕ) :
    ScalarSiegmund.lampertiDrift (drift s n) = beta (primalSlope s n) (primalIntercept s) :=
  lampertiDrift_affine _ _

theorem dualDrift_eq_affine (s : ℂ) (n : ℕ) :
    dualDrift s n = fun x => dualSlope s n * x + dualIntercept s := by
  funext x
  unfold dualDrift dualSlope dualIntercept
  ring

theorem lampertiDrift_dual (s : ℂ) (n : ℕ) :
    ScalarSiegmund.lampertiDrift (dualDrift s n) = beta (dualSlope s n) (dualIntercept s) := by
  rw [dualDrift_eq_affine]
  exact lampertiDrift_affine _ _

theorem hasDerivAt_beta (c d y : ℝ) :
    HasDerivAt (beta c d) (betaDerivative c d y) y := by
  have h := (((Real.hasDerivAt_sinh y).const_mul (c - 1)).add_const d).div
    (Real.hasDerivAt_cosh y) (Real.cosh_pos y).ne'
  convert h using 1 <;> try rfl
  unfold betaDerivative
  field_simp [(Real.cosh_pos y).ne']
  nlinarith [congrArg (fun z : ℝ => (c - 1) * z) (Real.cosh_sq_sub_sinh_sq y)]

theorem hasDerivAt_primitive (c d y : ℝ) :
    HasDerivAt (primitive c d) (beta c d y / 2) y := by
  have hlog := ((Real.hasDerivAt_cosh y).log (Real.cosh_pos y).ne').const_mul ((c - 1) / 2)
  have hatan := ((Real.hasDerivAt_arctan (Real.sinh y)).comp y
    (Real.hasDerivAt_sinh y)).const_mul (d / 2)
  convert hlog.add hatan using 1 <;> try rfl
  simp only [one_div, beta]
  rw [← Real.cosh_sq']
  field_simp [(Real.cosh_pos y).ne']

theorem potential_eq_deriv (c d y : ℝ) :
    potential c d y = beta c d y ^ 2 / 4 + deriv (beta c d) y / 2 := by
  rw [potential, (hasDerivAt_beta c d y).deriv]

theorem continuous_beta (c d : ℝ) : Continuous (beta c d) :=
  Differentiable.continuous (fun y => (hasDerivAt_beta c d y).differentiableAt)

theorem continuous_primitive (c d : ℝ) : Continuous (primitive c d) :=
  Differentiable.continuous (fun y => (hasDerivAt_primitive c d y).differentiableAt)

theorem continuous_potential (c d : ℝ) : Continuous (potential c d) := by
  have hβ := continuous_beta c d
  have hC : ∀ y : ℝ, Real.cosh y ^ 2 ≠ 0 := fun y => pow_ne_zero _ (Real.cosh_pos y).ne'
  unfold potential betaDerivative
  fun_prop

theorem abs_beta_le (c d y : ℝ) : |beta c d y| ≤ driftBound c d := by
  rw [beta_eq_tanh, driftBound]
  have hC := Real.one_le_cosh y
  calc
    _ ≤ |(c - 1) * Real.tanh y| + |d / Real.cosh y| := abs_add_le _ _
    _ ≤ |c - 1| + |d| := by
      rw [abs_mul, abs_div, abs_of_pos (Real.cosh_pos y)]
      exact add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_lt_one y).le)
        ((div_le_iff₀ (Real.cosh_pos y)).mpr (le_mul_of_one_le_right (abs_nonneg _) hC))

theorem abs_betaDerivative_le (c d y : ℝ) : |betaDerivative c d y| ≤ driftBound c d := by
  rw [betaDerivative, driftBound, abs_div, abs_of_pos (sq_pos_of_pos (Real.cosh_pos y))]
  apply (div_le_iff₀ (sq_pos_of_pos (Real.cosh_pos y))).2
  have hc : 1 ≤ Real.cosh y ^ 2 := by nlinarith [Real.one_le_cosh y]
  have hs : |Real.sinh y| ≤ Real.cosh y ^ 2 := by
    nlinarith [Real.cosh_sq_sub_sinh_sq y, sq_abs (Real.sinh y),
      sq_nonneg (|Real.sinh y| - 1 / 2)]
  calc
    _ ≤ |c - 1| + |d| * |Real.sinh y| := by simpa only [abs_mul] using abs_sub (c - 1) (d * Real.sinh y)
    _ ≤ |c - 1| * Real.cosh y ^ 2 + |d| * Real.cosh y ^ 2 :=
      add_le_add (le_mul_of_one_le_right (abs_nonneg _) hc)
        (mul_le_mul_of_nonneg_left hs (abs_nonneg _))
    _ = _ := by ring

theorem abs_potential_le (c d y : ℝ) : |potential c d y| ≤ potentialBound c d := by
  unfold potential potentialBound
  apply (abs_add_le _ _).trans
  rw [abs_div, abs_div, abs_pow, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact add_le_add (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _)
    (abs_beta_le c d y) _) (by norm_num))
    (div_le_div_of_nonneg_right (abs_betaDerivative_le c d y) (by norm_num))

theorem primitive_lipschitz (c d : ℝ) :
    LipschitzWith ⟨driftBound c d / 2, by unfold driftBound; positivity⟩ (primitive c d) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun y => (hasDerivAt_primitive c d y).differentiableAt)
  intro y
  apply NNReal.coe_le_coe.mp
  change ‖deriv (primitive c d) y‖ ≤ driftBound c d / 2
  rw [(hasDerivAt_primitive c d y).deriv, Real.norm_eq_abs, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact div_le_div_of_nonneg_right (abs_beta_le c d y) (by norm_num)

theorem abs_primitive_sub_le (c d x y : ℝ) :
    |primitive c d y - primitive c d x| ≤ (driftBound c d / 2) * |y - x| := by
  let M : ℝ≥0 := ⟨driftBound c d / 2, by unfold driftBound; positivity⟩
  have hM : (M : ℝ) = driftBound c d / 2 := rfl
  have h : LipschitzWith M (primitive c d) := primitive_lipschitz c d
  simpa only [Real.dist_eq, hM] using h.dist_le_mul y x

/-- The Lebesgue speed density in the physical coordinate. -/
def affineSpeed (c d x : ℝ) : ℝ :=
  Real.rpow (a x) (c / 2 - 1) * Real.exp (d * Real.arctan x)

theorem affineSpeed_primal (s : ℂ) (n : ℕ) (x : ℝ) :
    affineSpeed (primalSlope s n) (primalIntercept s) x = speed s n x := by
  unfold affineSpeed primalSlope primalIntercept speed
  congr 2
  ring

theorem affineSpeed_dual (s : ℂ) (n : ℕ) (x : ℝ) :
    affineSpeed (dualSlope s n) (dualIntercept s) x = dualSpeed s n x := by
  unfold affineSpeed dualSlope dualIntercept dualSpeed
  congr 2
  ring

theorem affineSpeed_sinh (c d y : ℝ) :
    affineSpeed c d (Real.sinh y) = Real.exp (2 * primitive c d y) / Real.cosh y := by
  have hC := Real.cosh_pos y
  have ha : a (Real.sinh y) = Real.cosh y ^ 2 := (Real.cosh_sq' y).symm
  rw [affineSpeed, ha]
  change (Real.cosh y ^ 2) ^ (c / 2 - 1) * Real.exp (d * Real.arctan (Real.sinh y)) = _
  rw [Real.rpow_def_of_pos (sq_pos_of_pos hC), Real.log_pow, ← Real.exp_add]
  calc
    _ = Real.exp (2 * primitive c d y - Real.log (Real.cosh y)) := by
      congr 1
      unfold primitive
      push_cast
      ring
    _ = _ := by rw [Real.exp_sub, Real.exp_log hC]

theorem speed_sinh (s : ℂ) (n : ℕ) (y : ℝ) :
    speed s n (Real.sinh y) =
      Real.exp (2 * primitive (primalSlope s n) (primalIntercept s) y) / Real.cosh y := by
  rw [← affineSpeed_primal, affineSpeed_sinh]

theorem dualSpeed_sinh (s : ℂ) (n : ℕ) (y : ℝ) :
    dualSpeed s n (Real.sinh y) =
      Real.exp (2 * primitive (dualSlope s n) (dualIntercept s) y) / Real.cosh y := by
  rw [← affineSpeed_dual, affineSpeed_sinh]

theorem primitives_adjacent_sum (s : ℂ) (n : ℕ) (y : ℝ) :
    primitive (primalSlope s n) (primalIntercept s) y +
      primitive (dualSlope s (n + 1)) (dualIntercept s) y = Real.log (Real.cosh y) := by
  unfold primitive primalSlope primalIntercept dualSlope dualIntercept
  push_cast
  ring

theorem eigenfunction_sinh (s : ℂ) (n : ℕ) (y : ℝ) :
    dualEigenfunction s n (Real.sinh y) = Real.exp
      (primitive (primalSlope s n) (primalIntercept s) y -
        primitive (dualSlope s (n + 1)) (dualIntercept s) y) := by
  rw [dualEigenfunction_eq_speed, speed_sinh]
  calc
    _ = Real.exp (2 * primitive (primalSlope s n) (primalIntercept s) y -
        Real.log (Real.cosh y)) := by rw [Real.exp_sub, Real.exp_log (Real.cosh_pos y)]
    _ = _ := by
      congr 1
      linarith only [primitives_adjacent_sum s n y]

/-- Transport the physical scalar generator through the inverse Lamperti chart. -/
theorem affine_generator_transport (c d y : ℝ) (f : ℝ → ℝ) (hf : ContDiff ℝ 2 f) :
    a (Real.sinh y) * deriv (deriv f) (Real.sinh y) +
        (c * Real.sinh y + d) * deriv f (Real.sinh y) =
      deriv (deriv (f ∘ Real.sinh)) y + beta c d y * deriv (f ∘ Real.sinh) y := by
  have h₁ (z : ℝ) :
      HasDerivAt (f ∘ Real.sinh) (deriv f (Real.sinh z) * Real.cosh z) z :=
    ((hf.differentiable (by decide) (Real.sinh z)).hasDerivAt).comp z (Real.hasDerivAt_sinh z)
  have h₂ : ContDiff ℝ 1 (deriv f) := hf.deriv'
  have hsecond :
      deriv (deriv (f ∘ Real.sinh)) y =
        deriv (deriv f) (Real.sinh y) * Real.cosh y * Real.cosh y +
          deriv f (Real.sinh y) * Real.sinh y := by
    rw [show deriv (f ∘ Real.sinh) = fun z => deriv f (Real.sinh z) * Real.cosh z from
      funext fun z => (h₁ z).deriv]
    exact ((((h₂.differentiable (by decide) (Real.sinh y)).hasDerivAt).comp y
      (Real.hasDerivAt_sinh y)).mul (Real.hasDerivAt_cosh y)).deriv
  rw [(h₁ y).deriv, hsecond, beta, a, ← Real.cosh_sq']
  field_simp [(Real.cosh_pos y).ne']
  ring

private theorem additiveGenerator_exp_shift (c d C D y : ℝ) :
    let F := fun z => Real.exp (primitive C D z - primitive c d z)
    deriv (deriv F) y + beta c d y * deriv F y =
      F y * (potential C D y - potential c d y) := by
  let F := fun z => Real.exp (primitive C D z - primitive c d z)
  let L := fun z => beta C D z / 2 - beta c d z / 2
  have hf (z : ℝ) : HasDerivAt F (F z * L z) z :=
    ((hasDerivAt_primitive C D z).sub (hasDerivAt_primitive c d z)).exp
  have hl (z : ℝ) : HasDerivAt L (betaDerivative C D z / 2 - betaDerivative c d z / 2) z :=
    ((hasDerivAt_beta C D z).div_const 2).sub ((hasDerivAt_beta c d z).div_const 2)
  have hs : deriv (deriv F) y =
      F y * L y * L y + F y * (betaDerivative C D y / 2 - betaDerivative c d y / 2) := by
    rw [show deriv F = fun z => F z * L z from funext fun z => (hf z).deriv]
    exact ((hf y).mul (hl y)).deriv
  change deriv (deriv F) y + beta c d y * deriv F y =
    F y * (potential C D y - potential c d y)
  rw [hs, (hf y).deriv]
  unfold potential L
  ring

private theorem dualEigenfunction_contDiff (s : ℂ) (n : ℕ) :
    ContDiff ℝ 2 (dualEigenfunction s n) := by
  rw [show dualEigenfunction s n = speed s n from funext (dualEigenfunction_eq_speed s n)]
  unfold speed
  have ha : ContDiff ℝ 2 a := by unfold a; fun_prop
  have hatan : ContDiff ℝ 2 Real.arctan := Real.contDiff_arctan
  exact (ha.rpow contDiff_const (fun x => (a_pos x).ne')).mul
    ((contDiff_const.mul hatan).exp)

/-- The adjacent primal and dual potentials differ by the physical Doob eigenvalue.
This uses the checked generator identity after transport to Lamperti coordinates. -/
theorem adjacentPotential_difference (s : ℂ) (n : ℕ) (y : ℝ) :
    potential (primalSlope s n) (primalIntercept s) y -
      potential (dualSlope s (n + 1)) (dualIntercept s) y = dualEigenvalue s n := by
  have h := affine_generator_transport (dualSlope s (n + 1)) (dualIntercept s) y
    (dualEigenfunction s n) (dualEigenfunction_contDiff s n)
  have heq : dualGenerator s (n + 1) (dualEigenfunction s n) (Real.sinh y) =
      deriv (deriv (dualEigenfunction s n ∘ Real.sinh)) y +
        beta (dualSlope s (n + 1)) (dualIntercept s) y *
          deriv (dualEigenfunction s n ∘ Real.sinh) y := by
    unfold dualGenerator
    rw [dualDrift_eq_affine]
    exact h
  rw [dualGenerator_eigenfunction, show dualEigenfunction s n ∘ Real.sinh = fun z =>
    Real.exp (primitive (primalSlope s n) (primalIntercept s) z -
      primitive (dualSlope s (n + 1)) (dualIntercept s) z) from funext (eigenfunction_sinh s n),
    additiveGenerator_exp_shift, eigenfunction_sinh] at heq
  refine mul_left_cancel₀ (Real.exp_pos
    (primitive (primalSlope s n) (primalIntercept s) y -
      primitive (dualSlope s (n + 1)) (dualIntercept s) y)).ne' ?_
  exact heq.symm.trans (mul_comm _ _)

end HuaPickrell.ScalarGauge
