module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp

/-!
# The scalar Hua–Pickrell weight

This is the literal real-valued weight in equation (5), for complex `s`.
The Pearson identity checks the one-dimensional generator normalization in
the proof of Proposition 2.4. It is not yet a semigroup invariance theorem.
-/

@[expose] public section

open MeasureTheory

namespace MatrixBougerol

/-- Equation (5)'s one-particle weight, also the scalar reversible weight
in the proof of Proposition 2.4. -/
noncomputable def scalarWeight (s : ℂ) (N : ℕ) (x : ℝ) : ℝ :=
  (1 + x ^ 2) ^ (-s.re - (N : ℝ)) * Real.exp (2 * s.im * Real.arctan x)

theorem scalarWeight_pos (s : ℂ) (N : ℕ) (x : ℝ) : 0 < scalarWeight s N x := by
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.exp_pos _)

theorem scalarWeight_eq_exp (s : ℂ) (N : ℕ) (x : ℝ) :
    scalarWeight s N x = Real.exp
      ((-s.re - (N : ℝ)) * Real.log (1 + x ^ 2) + 2 * s.im * Real.arctan x) := by
  rw [scalarWeight, Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
  congr 1
  ring

/-- Logarithmic derivative, with the imaginary part of `s` retained. -/
theorem hasDerivAt_scalarWeight (s : ℂ) (N : ℕ) (x : ℝ) :
    HasDerivAt (scalarWeight s N)
      (((-2 * (s.re + (N : ℝ)) * x + 2 * s.im) / (1 + x ^ 2)) *
        scalarWeight s N x) x := by
  have hp : 1 + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      using ((hasDerivAt_id x).pow 2).const_add 1
  have hl := (hq.log hp).const_mul (-s.re - (N : ℝ))
  have ha := (Real.hasDerivAt_arctan x).const_mul (2 * s.im)
  have hh := (hl.add ha).exp
  change HasDerivAt (fun y => scalarWeight s N y) _ x
  simp_rw [scalarWeight_eq_exp]
  convert hh using 1
  dsimp only [Pi.add_apply]
  field_simp
  ring

/-- Pearson's identity `(a w)' = b w`, where `a = 1+x^2` and `b` is the
scalar generator drift printed in the proof of Proposition 2.4. -/
theorem hasDerivAt_diffusion_mul_scalarWeight (s : ℂ) (N : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => (1 + y ^ 2) * scalarWeight s N y)
      ((((2 - 2 * (N : ℝ) - 2 * s.re) * x + 2 * s.im)) * scalarWeight s N x) x := by
  have hp : 1 + x ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hq : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
    simpa only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      using ((hasDerivAt_id x).pow 2).const_add 1
  convert hq.mul (hasDerivAt_scalarWeight s N x) using 1
  field_simp
  ring

theorem continuous_scalarWeight (s : ℂ) (N : ℕ) : Continuous (scalarWeight s N) := by
  exact continuous_iff_continuousAt.mpr fun x => (hasDerivAt_scalarWeight s N x).continuousAt

/-- The complex skew factor is uniformly bounded for every imaginary part. -/
theorem scalarWeight_le (s : ℂ) (N : ℕ) (x : ℝ) :
    scalarWeight s N x ≤ Real.exp (|s.im| * Real.pi) *
      (1 + x ^ 2) ^ (-s.re - (N : ℝ)) := by
  have ha : |Real.arctan x| ≤ Real.pi / 2 :=
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  have hb : 2 * s.im * Real.arctan x ≤ |s.im| * Real.pi := by
    calc
      _ ≤ |2 * s.im * Real.arctan x| := le_abs_self _
      _ = 2 * |s.im| * |Real.arctan x| := by rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      _ ≤ 2 * |s.im| * (Real.pi / 2) := mul_le_mul_of_nonneg_left ha (by positivity)
      _ = _ := by ring
  dsimp [scalarWeight]
  calc
    _ ≤ (1 + x ^ 2) ^ (-s.re - (N : ℝ)) * Real.exp (|s.im| * Real.pi) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hb) (Real.rpow_nonneg (by positivity) _)
    _ = _ := mul_comm _ _

/-- Integrability for the full complex-parameter scalar weight. The exact
condition is on `Re(s)+N`; no reality assumption on `s` is introduced. -/
theorem integrable_scalarWeight (s : ℂ) (N : ℕ) (hs : 1 / 2 < s.re + (N : ℝ)) :
    Integrable (scalarWeight s N) := by
  have hr : (Module.finrank ℝ ℝ : ℝ) < 2 * (s.re + (N : ℝ)) := by
    simpa using (show (1 : ℝ) < 2 * (s.re + (N : ℝ)) by linarith only [hs])
  have hi : Integrable (fun x : ℝ => (1 + x ^ 2) ^ (-s.re - (N : ℝ))) := by
    convert (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ)) hr) using 1
    ext x
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  apply (hi.const_mul (Real.exp (|s.im| * Real.pi))).mono'
    (continuous_scalarWeight s N).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_pos (scalarWeight_pos s N x)]
    exact scalarWeight_le s N x

/-- For positive dimension, the paper's strict parameter range implies
the scalar integrability condition above. -/
theorem integrable_scalarWeight_of_paper_range (s : ℂ) (N : ℕ)
    (hN : 0 < N) (hs : -(1 / 2 : ℝ) < s.re) : Integrable (scalarWeight s N) := by
  apply integrable_scalarWeight
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  linarith only [hn, hs]

end MatrixBougerol
