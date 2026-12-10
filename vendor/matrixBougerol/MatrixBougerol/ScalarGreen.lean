module

public import MatrixBougerol.ScalarWeight
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # Compactly supported Green identity for the scalar Hua–Pickrell generator

This proves infinitesimal invariance and symmetry of the differential
expression, not stationarity or reversibility of a constructed semigroup.
-/

@[expose] public section

open MeasureTheory

namespace MatrixBougerol
namespace ScalarGreen

/-- The scalar generator printed in the proof of Proposition 2.4. -/
noncomputable def scalarGenerator (s : ℂ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (1 + x ^ 2) * deriv (deriv g) x +
    ((2 - 2 * (N : ℝ) - 2 * s.re) * x + 2 * s.im) * deriv g x

noncomputable def scalarFlux (s : ℂ) (N : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  ((1 + x ^ 2) * scalarWeight s N x) * deriv g x

theorem hasDerivAt_scalarFlux (s : ℂ) (N : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (x : ℝ) :
    HasDerivAt (scalarFlux s N g) (scalarGenerator s N g x * scalarWeight s N x) x := by
  have hh := (hasDerivAt_diffusion_mul_scalarWeight s N x).mul
    (hg.differentiable_deriv_two x).hasDerivAt
  convert hh using 1
  · rfl
  · dsimp only [scalarGenerator]
    ring

theorem continuous_scalarGenerator (s : ℂ) (N : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (scalarGenerator s N g) := by
  have hg1 : ContDiff ℝ 1 (deriv g) := hg.deriv'
  have hc1 : Continuous (deriv g) := hg1.continuous
  have hc2 : Continuous (deriv (deriv g)) := hg1.continuous_deriv_one
  unfold scalarGenerator
  fun_prop

theorem hasCompactSupport_scalarGenerator (s : ℂ) (N : ℕ) {g : ℝ → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (scalarGenerator s N g) := by
  exact (hg.deriv.deriv.mul_left).add (hg.deriv.mul_left)

theorem continuous_scalarFlux (s : ℂ) (N : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) :
    Continuous (scalarFlux s N g) := by
  have hc : Continuous (deriv g) := (show ContDiff ℝ 1 (deriv g) from hg.deriv').continuous
  exact ((continuous_const.add (continuous_id.pow 2)).mul (continuous_scalarWeight s N)).mul hc

theorem hasCompactSupport_scalarFlux (s : ℂ) (N : ℕ) {g : ℝ → ℝ}
    (hg : HasCompactSupport g) : HasCompactSupport (scalarFlux s N g) := hg.deriv.mul_left

/-- The full Green identity. Only g needs compact support; arbitrary C1 f
is allowed because g and its derivatives supply all compact-support bounds. -/
theorem scalar_green (s : ℂ) (N : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    (∫ x, f x * scalarGenerator s N g x * scalarWeight s N x) =
      -(∫ x, (1 + x ^ 2) * deriv f x * deriv g x * scalarWeight s N x) := by
  have hG := continuous_scalarGenerator s N hg
  have hGc := hasCompactSupport_scalarGenerator s N hgc
  have hF := continuous_scalarFlux s N hg
  have hFc := hasCompactSupport_scalarFlux s N hgc
  have hi1 : Integrable (fun x => f x * (scalarGenerator s N g x * scalarWeight s N x)) :=
    (hf.continuous.mul (hG.mul (continuous_scalarWeight s N))).integrable_of_hasCompactSupport
      ((hGc.mul_right).mul_left)
  have hi2 : Integrable (fun x => deriv f x * scalarFlux s N g x) :=
    (hf.continuous_deriv_one.mul hF).integrable_of_hasCompactSupport hFc.mul_left
  have hi3 : Integrable (fun x => f x * scalarFlux s N g x) :=
    (hf.continuous.mul hF).integrable_of_hasCompactSupport hFc.mul_left
  have hh := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := scalarFlux s N g) (u' := deriv f)
    (v' := fun x => scalarGenerator s N g x * scalarWeight s N x)
    (fun x _ => (hf.differentiable (by norm_num) x).hasDerivAt)
    (fun x _ => hasDerivAt_scalarFlux s N hg x) hi1 hi2 hi3
  calc
    _ = ∫ x, f x * (scalarGenerator s N g x * scalarWeight s N x) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
    _ = -(∫ x, deriv f x * scalarFlux s N g x) := hh
    _ = _ := by
      congr 1
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by dsimp only [scalarFlux]; ring

/-- Infinitesimal invariance, before constructing any transition law. -/
theorem scalar_infinitesimal_invariance (s : ℂ) (N : ℕ) {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hgc : HasCompactSupport g) :
    (∫ x, scalarGenerator s N g x * scalarWeight s N x) = 0 := by
  simpa using scalar_green s N (f := fun _ => 1) contDiff_const hg hgc

/-- Symmetry on C2 compactly supported test functions. -/
theorem scalar_generator_symmetry (s : ℂ) (N : ℕ) {f g : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    (∫ x, f x * scalarGenerator s N g x * scalarWeight s N x) =
      ∫ x, g x * scalarGenerator s N f x * scalarWeight s N x := by
  rw [scalar_green s N (hf.of_le (by norm_num)) hg hgc,
    scalar_green s N (hg.of_le (by norm_num)) hf hfc]
  congr 1
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => by ring

end ScalarGreen
end MatrixBougerol
