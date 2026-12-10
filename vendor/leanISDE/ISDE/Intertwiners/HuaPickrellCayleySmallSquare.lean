import ISDE.Intertwiners.HuaPickrellFiniteCorrelations
import ISDE.Intertwiners.HuaPickrellGaussianRemainder
import CauchyMoments.CauchyDensityBound
import CauchyMoments.CayleyAngles
import CauchyMoments.CayleyHaar
import CauchyMoments.CircularEigenangles
import MatrixBougerol.HuaPickrellMatrixMeasure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Pi
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Integration of the angular one-point bounds in Qiu, arXiv:1410.1167v1,
Proposition 2.2, equations (24)–(30), in the coordinate `x = tan(θ/2)`.
The envelope is for raw finite eigenvalues; the squared statistic uses
eigenvalues divided by the rank. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Interval

namespace ISDE

open CauchyMoments OrbitalBeta.Draft

/-- The bound (N) for the nonnegative parameter and
(N + N^{1+2s}|1+e^{iθ}|^{2s}) for the negative parameter, both in the
Cayley coordinate with its Jacobian. Numerical factors independent of rank
are absorbed into the multiplier of the envelope. -/
def huaPickrellCayleyIntensityEnvelope (s : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ) / (1 + x ^ 2) +
    if s < 0 then (N : ℝ) ^ (1 + 2 * s) * (1 + x ^ 2) ^ (-1 - s) else 0

/-- The real one-point estimate needed from Qiu (27)–(30), expressed for
the exact one-point density of the finite signed equilibrium law. -/
def HuaPickrellRealCayleyIntensityBound (s : ℝ) (hs : (-1 / 2 : ℝ) < s) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ᵐ x ∂(volume : Measure ℝ),
    generalizedCauchyOnePointDensity s (n + 1) hs x ≤
      C * huaPickrellCayleyIntensityEnvelope s (n + 1) x

private theorem integral_abs_rpow_symmetric {p t : ℝ} (hp : 0 < p) (ht : 0 ≤ t) :
    (∫ x in -t..t, |x| ^ p) = 2 * t ^ (p + 1) / (p + 1) := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun x : ℝ => |x| ^ p) volume a b :=
    fun _ _ => (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).intervalIntegrable _ _
  have hright : (∫ x in (0 : ℝ)..t, |x| ^ p) = t ^ (p + 1) / (p + 1) := by
    rw [intervalIntegral.integral_congr (g := fun x : ℝ => x ^ p)
      (fun x hx => by rw [uIcc_of_le ht] at hx; rw [abs_of_nonneg hx.1]),
      integral_rpow (Or.inl (show -1 < p by linarith)),
      Real.zero_rpow (show p + 1 ≠ 0 by linarith), sub_zero]
  have hleft : (∫ x in -t..(0 : ℝ), |x| ^ p) = ∫ x in (0 : ℝ)..t, |x| ^ p := by
    simpa only [abs_neg, neg_zero, neg_neg] using
      (intervalIntegral.integral_comp_neg (a := 0) (b := t) (fun x : ℝ => |x| ^ p)).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-t) 0) (hi 0 t),
    hleft, hright]
  ring

private theorem sq_mul_cayley_rpow_le {s : ℝ} (hs : (-1 / 2 : ℝ) < s) (hx : ℝ) :
    hx ^ 2 * (1 + hx ^ 2) ^ (-1 - s) ≤ |hx| ^ (-2 * s) := by
  by_cases h0 : hx = 0
  · subst hx
    simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, abs_zero]
    exact Real.rpow_nonneg le_rfl _
  have hx2 : 0 < hx ^ 2 := sq_pos_of_ne_zero h0
  calc
    hx ^ 2 * (1 + hx ^ 2) ^ (-1 - s) ≤ hx ^ 2 * (hx ^ 2) ^ (-1 - s) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hx2 (by linarith) (by linarith)) hx2.le
    _ = (hx ^ 2) ^ (-s) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (hx ^ 2)]
      rw [← Real.rpow_add hx2]
      congr 1
      ring
    _ = |hx| ^ (-2 * s) := by
      rw [← sq_abs hx, ← Real.rpow_natCast_mul (abs_nonneg hx)]
      congr 1
      push_cast
      ring

private theorem sq_div_one_add_sq_le (x : ℝ) : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

private theorem cayley_rpow_rank_cancel {N ε p : ℝ}
    (hN : 0 < N) (hε : 0 ≤ ε) :
    N ^ (-1 - p) * (N * ε) ^ (p + 1) = ε ^ (p + 1) := by
  rw [Real.mul_rpow hN.le hε, ← mul_assoc, ← Real.rpow_add hN]
  rw [show -1 - p + (p + 1) = 0 by ring, Real.rpow_zero, one_mul]

/-- The test appearing in the finite small-square statistic, applied to
raw eigenvalues. The normalization therefore belongs inside the test. -/
def huaPickrellCayleySmallSquareTest (N : ℕ) (ε x : ℝ) : ℝ :=
  if |x / (N : ℝ)| ≤ ε then (x / (N : ℝ)) ^ 2 else 0

theorem measurable_huaPickrellCayleySmallSquareTest (N : ℕ) (ε : ℝ) :
    Measurable (huaPickrellCayleySmallSquareTest N ε) := by
  have h : Continuous fun x : ℝ => x / (N : ℝ) := continuous_id.div_const _
  exact Measurable.ite (measurableSet_le (continuous_abs.comp h).measurable measurable_const)
    (h.pow 2).measurable measurable_const

theorem huaPickrellCayleySmallSquareTest_nonneg (N : ℕ) (ε x : ℝ) :
    0 ≤ huaPickrellCayleySmallSquareTest N ε x := by
  unfold huaPickrellCayleySmallSquareTest
  split_ifs <;> positivity

theorem norm_huaPickrellCayleySmallSquareTest_le (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    ‖huaPickrellCayleySmallSquareTest N ε x‖ ≤ ε ^ 2 := by
  rw [Real.norm_of_nonneg (huaPickrellCayleySmallSquareTest_nonneg N ε x)]
  unfold huaPickrellCayleySmallSquareTest
  split_ifs with hx
  · exact sq_le_sq.mpr (by rwa [abs_of_nonneg hε])
  · positivity

/-- The pointwise bound for the product of the raw density envelope and
the squared normalized coordinate. The negative-parameter term is the
integrable power from the last estimate in Qiu (30). -/
private theorem cayleyEnvelope_smallSquare_pointwise {s : ℝ} (hs : (-1 / 2 : ℝ) < s)
    {N : ℕ} (hN : 0 < N) (x : ℝ) :
    (x / (N : ℝ)) ^ 2 * huaPickrellCayleyIntensityEnvelope s N x ≤
      1 / (N : ℝ) + if s < 0 then (N : ℝ) ^ (2 * s - 1) * |x| ^ (-2 * s) else 0 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hMain : (x / (N : ℝ)) ^ 2 * ((N : ℝ) / (1 + x ^ 2)) ≤ 1 / (N : ℝ) := by
    calc
      (x / (N : ℝ)) ^ 2 * ((N : ℝ) / (1 + x ^ 2)) =
          (x ^ 2 / (1 + x ^ 2)) * (1 / (N : ℝ)) := by
        field_simp
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (sq_div_one_add_sq_le x) (by positivity : 0 ≤ 1 / (N : ℝ))
  unfold huaPickrellCayleyIntensityEnvelope
  rw [mul_add]
  apply add_le_add hMain
  split_ifs with hneg
  · have hRank : (N : ℝ) ^ (1 + 2 * s) / (N : ℝ) ^ (2 : ℕ) =
        (N : ℝ) ^ (2 * s - 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_sub hNr]
      congr 1
      push_cast
      ring
    calc
      (x / (N : ℝ)) ^ 2 * ((N : ℝ) ^ (1 + 2 * s) * (1 + x ^ 2) ^ (-1 - s)) =
          ((N : ℝ) ^ (1 + 2 * s) / (N : ℝ) ^ (2 : ℕ)) *
            (x ^ 2 * (1 + x ^ 2) ^ (-1 - s)) := by
        rw [div_pow]
        ring
      _ ≤ _ := by
        rw [hRank]
        exact mul_le_mul_of_nonneg_left (sq_mul_cayley_rpow_le hs x) (by positivity)
  · simp

/-- Integrating the real Cayley envelope yields the two terms in Qiu's
estimate. The power term occurs only for negative real parameter. -/
theorem integral_huaPickrellCayleySmallSquareTest_le
    {s : ℝ} (hs : (-1 / 2 : ℝ) < s) {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 < ε)
    {ρ : ℝ → ℝ} (hρ : Integrable ρ) {C : ℝ} (hC : 0 ≤ C)
    (hEnvelope : ∀ᵐ x ∂(volume : Measure ℝ), ρ x ≤ C * huaPickrellCayleyIntensityEnvelope s N x) :
    (∫ x, huaPickrellCayleySmallSquareTest N ε x * ρ x) ≤
      C * (2 * ε + if s < 0 then 2 * ε ^ (1 - 2 * s) / (1 - 2 * s) else 0) := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let t : ℝ := (N : ℝ) * ε
  have ht : 0 ≤ t := mul_nonneg hNr.le hε.le
  have hCut (x : ℝ) : |x / (N : ℝ)| ≤ ε ↔ x ∈ Icc (-t) t := by
    rw [abs_div, abs_of_pos hNr, div_le_iff₀ hNr, mul_comm ε, abs_le]
    rfl
  have hEq (x : ℝ) : huaPickrellCayleySmallSquareTest N ε x * ρ x =
      (Icc (-t) t).indicator (fun y => (y / (N : ℝ)) ^ 2 * ρ y) x := by
    simp only [huaPickrellCayleySmallSquareTest, hCut]
    by_cases hx : x ∈ Icc (-t) t <;> simp [hx]
  have hInt : Integrable (fun x => huaPickrellCayleySmallSquareTest N ε x * ρ x) :=
    hρ.bdd_mul (measurable_huaPickrellCayleySmallSquareTest N ε).aestronglyMeasurable
      (Eventually.of_forall (norm_huaPickrellCayleySmallSquareTest_le N hε.le))
  have hab : -t ≤ t := by linarith
  have hIntI : IntervalIntegrable (fun x => (x / (N : ℝ)) ^ 2 * ρ x) volume (-t) t := by
    apply hInt.intervalIntegrable.congr
    intro x hx
    rw [uIoc_of_le hab] at hx
    change huaPickrellCayleySmallSquareTest N ε x * ρ x = _
    rw [hEq, indicator_of_mem (Ioc_subset_Icc_self hx)]
  let L (x : ℝ) : ℝ :=
    1 / (N : ℝ) + if s < 0 then (N : ℝ) ^ (2 * s - 1) * |x| ^ (-2 * s) else 0
  have hLe : (fun x => (x / (N : ℝ)) ^ 2 * ρ x) ≤ᵐ[volume] (fun x => C * L x) := by
    filter_upwards [hEnvelope] with x hx
    calc
      (x / (N : ℝ)) ^ 2 * ρ x ≤ (x / (N : ℝ)) ^ 2 *
          (C * huaPickrellCayleyIntensityEnvelope s N x) :=
        mul_le_mul_of_nonneg_left hx (sq_nonneg _)
      _ = C * ((x / (N : ℝ)) ^ 2 * huaPickrellCayleyIntensityEnvelope s N x) := by ring
      _ ≤ C * L x := mul_le_mul_of_nonneg_left (cayleyEnvelope_smallSquare_pointwise hs hN x) hC
  have hIntL : IntervalIntegrable L volume (-t) t := by
    by_cases hneg : s < 0
    · simp only [L, ite_eq_left hneg]
      exact intervalIntegrable_const.add
        ((continuous_abs.rpow_const (fun _ => Or.inr (by linarith : 0 ≤ -2 * s))).intervalIntegrable
          (-t) t |>.const_mul ((N : ℝ) ^ (2 * s - 1)))
    · simpa only [L, ite_eq_right hneg, add_zero] using
        (intervalIntegrable_const (c := (1 / (N : ℝ))) (μ := volume) (a := -t) (b := t))
  have hMain : (∫ _ : ℝ in -t..t, 1 / (N : ℝ)) = 2 * ε := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    dsimp [t]
    field_simp
    ring
  have hL : (∫ x in -t..t, L x) =
      2 * ε + if s < 0 then 2 * ε ^ (1 - 2 * s) / (1 - 2 * s) else 0 := by
    by_cases hneg : s < 0
    · simp only [L, ite_eq_left hneg]
      have hp : 0 < -2 * s := by linarith
      have hPow : IntervalIntegrable (fun x : ℝ => |x| ^ (-2 * s)) volume (-t) t :=
        (continuous_abs.rpow_const (fun _ => Or.inr hp.le)).intervalIntegrable (-t) t
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := volume)) (hPow.const_mul _), hMain,
        intervalIntegral.integral_const_mul, integral_abs_rpow_symmetric hp ht]
      congr 1
      have hExp : 2 * s - 1 = -1 - (-2 * s) := by ring
      rw [hExp, ← mul_div_assoc, mul_left_comm, cayley_rpow_rank_cancel hNr hε.le,
        show -2 * s + 1 = 1 - 2 * s by ring]
    · simpa only [L, ite_eq_right hneg, add_zero] using hMain
  calc
    (∫ x, huaPickrellCayleySmallSquareTest N ε x * ρ x) =
        ∫ x in -t..t, (x / (N : ℝ)) ^ 2 * ρ x := by
      simp_rw [hEq]
      rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
        intervalIntegral.integral_of_le hab]
    _ ≤ ∫ x in -t..t, C * L x :=
      intervalIntegral.integral_mono_ae hab hIntI (hIntL.const_mul C) hLe
    _ = _ := by rw [intervalIntegral.integral_const_mul, hL]

/-- The exact real one-point estimate from Qiu suffices for Proposition 2.2
on the actual finite signed Hua–Pickrell equilibrium rows. -/
theorem huaPickrellFiniteSmallSquareBound_of_realCayleyIntensityBound
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s) (hEnvelope : HuaPickrellRealCayleyIntensityBound s hs) :
    HuaPickrellFiniteSmallSquareBound (s : ℂ) (by simpa only [Complex.ofReal_re] using hs) := by
  obtain ⟨C, hC, hCayley⟩ := hEnvelope
  let K := 2 + if s < 0 then 2 / (1 - 2 * s) else 0
  have hK : 0 ≤ K := by
    dsimp [K]
    split_ifs with hneg
    · have : 0 < 1 - 2 * s := by linarith
      positivity
    · positivity
  refine ⟨C * K, mul_nonneg hC hK, fun n ε hε hε₁ => ?_⟩
  let hsc : (-1 / 2 : ℝ) < (s : ℂ).re := by simpa only [Complex.ofReal_re] using hs
  let μ := huaPickrellSignedRowMeasure (s : ℂ) (n + 1) hsc
  let g := huaPickrellCayleySmallSquareTest (n + 1) ε
  have hg := measurable_huaPickrellCayleySmallSquareTest (n + 1) ε
  have hg₀ := huaPickrellCayleySmallSquareTest_nonneg (n + 1) ε
  have hb := norm_huaPickrellCayleySmallSquareTest_le (n + 1) hε.le
  have hInt : Integrable (huaPickrellFiniteSmallSquare n ε) μ := by
    apply Integrable.of_bound (measurable_huaPickrellFiniteSmallSquare n ε).aestronglyMeasurable
      ((n + 1 : ℕ) * ε ^ 2)
    refine Eventually.of_forall fun b => ?_
    change ‖∑ j : Fin (n + 1), g (b.val j)‖ ≤ _
    exact (norm_sum_le _ _).trans (by
      calc
        (∑ j : Fin (n + 1), ‖g (b.val j)‖) ≤ ∑ _ : Fin (n + 1), ε ^ 2 :=
          Finset.sum_le_sum (fun j _ => hb (b.val j))
        _ = _ := by simp [nsmul_eq_mul])
  change (∫⁻ b, ENNReal.ofReal (huaPickrellFiniteSmallSquare n ε b) ∂μ) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
    (Eventually.of_forall fun b => Finset.sum_nonneg (fun j _ => hg₀ (b.val j)))]
  apply ENNReal.ofReal_mono
  change (∫ b : Row (n + 1), ∑ j : Fin (n + 1), g (b.val j) ∂μ) ≤ _
  rw [integral_huaPickrellSignedRow_onePoint s (n + 1) hs g hg (ε ^ 2) hb]
  apply (integral_huaPickrellCayleySmallSquareTest_le hs (Nat.succ_pos n) hε
    (integrable_generalizedCauchyOnePointDensity s (n + 1) hs) hC (hCayley n)).trans
  apply le_trans (mul_le_mul_of_nonneg_left ?_ hC) (by rw [mul_assoc])
  dsimp [K]
  rw [add_mul]
  apply add_le_add le_rfl
  split_ifs with hneg
  · have hPos : 0 < 1 - 2 * s := by linarith
    have hPow : ε ^ (1 - 2 * s) ≤ ε := Real.rpow_le_self_of_le_one hε.le hε₁ (by linarith)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hPow (by norm_num)) hPos.le
  · rw [zero_mul]

/-- The pinned Cauchy-moments weighted intensity bound supplies Qiu's
nonnegative-parameter envelope when (1/2 < s). -/
theorem huaPickrellRealCayleyIntensityBound_of_half_lt (s : ℝ) (hs : (1 / 2 : ℝ) < s) :
    HuaPickrellRealCayleyIntensityBound s (by linarith) := by
  have hs₀ : 0 < s := by linarith
  refine ⟨cauchyDensityBoundConstant s, (cauchyDensityBoundConstant_pos s hs).le, fun n => ?_⟩
  filter_upwards with x
  have h := weighted_cauchyDensity_le s n hs x
  rw [generalizedCauchyOnePointDensity_eq_positive s (n + 1) hs₀,
    huaPickrellCayleyIntensityEnvelope, ite_eq_right hs₀.not_gt, add_zero,
    ← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  simpa only [mul_comm (pseudoJacobiKernelDensity s (n + 1) hs₀ x) (1 + x ^ 2)] using h

/-- Qiu's finite small-square estimate at real parameter (s > 1/2). -/
theorem huaPickrellFiniteSmallSquareBound_of_half_lt (s : ℝ) (hs : (1 / 2 : ℝ) < s) :
    HuaPickrellFiniteSmallSquareBound (s : ℂ) (by simp only [Complex.ofReal_re]; linarith) :=
  huaPickrellFiniteSmallSquareBound_of_realCayleyIntensityBound s (by linarith)
    (huaPickrellRealCayleyIntensityBound_of_half_lt s hs)

/-- The principal Cayley angle taking raw eigenvalues to `(-π, π)`. -/
def huaPickrellCayleyAngle (x : ℝ) : ℝ := 2 * Real.arctan x

theorem continuous_huaPickrellCayleyAngle : Continuous huaPickrellCayleyAngle :=
  Real.continuous_arctan.const_mul _

theorem range_huaPickrellCayleyAngle : range huaPickrellCayleyAngle = Ioo (-Real.pi) Real.pi := by
  ext θ
  constructor
  · rintro ⟨x, rfl⟩
    exact cayleyAngle_mem_Ioo x
  · exact fun hθ => ⟨Real.tan (θ / 2), arctan_tan_half_principal θ hθ⟩

theorem tan_half_huaPickrellCayleyAngle (x : ℝ) :
    Real.tan (huaPickrellCayleyAngle x / 2) = x := by
  rw [show huaPickrellCayleyAngle x / 2 = Real.arctan x by unfold huaPickrellCayleyAngle; ring,
    Real.tan_arctan]

theorem hasDerivAt_huaPickrellCayleyAngle (x : ℝ) :
    HasDerivAt huaPickrellCayleyAngle (2 / (1 + x ^ 2)) x := by
  unfold huaPickrellCayleyAngle
  convert (Real.hasDerivAt_arctan x).const_mul 2 using 1
  rw [mul_one_div]

theorem injective_huaPickrellCayleyAngle : Function.Injective huaPickrellCayleyAngle := by
  intro x y h
  have he : huaPickrellCayleyAngle x / 2 = huaPickrellCayleyAngle y / 2 := congrArg (fun a => a / 2) h
  simpa only [tan_half_huaPickrellCayleyAngle] using congrArg Real.tan he

/-- The actual finite first intensity after the Cayley change of variables,
with respect to (dθ/(2π)) on the principal angular interval. -/
def huaPickrellAngularOnePointDensity (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (θ : ℝ) : ℝ :=
  let x := Real.tan (θ / 2)
  Real.pi * (1 + x ^ 2) * generalizedCauchyOnePointDensity s N hs x

theorem huaPickrellAngularOnePointDensity_cayleyAngle (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (x : ℝ) :
    huaPickrellAngularOnePointDensity s N hs (huaPickrellCayleyAngle x) =
      Real.pi * (1 + x ^ 2) * generalizedCauchyOnePointDensity s N hs x := by
  unfold huaPickrellAngularOnePointDensity
  rw [tan_half_huaPickrellCayleyAngle]

/-- Equation (22) at the level of every bounded measurable one-point
statistic. The principal angular density carries the exact Haar
normalization (1/(2π)). -/
theorem integral_huaPickrellSignedRow_angularOnePoint (s : ℝ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s) (g : ℝ → ℝ) (hg : Measurable g) (C : ℝ)
    (hC : ∀ θ, ‖g θ‖ ≤ C) :
    (∫ b : Row N, (∑ j : Fin N, g (huaPickrellCayleyAngle (b.val j)))
        ∂huaPickrellSignedRowMeasure (s : ℂ) N (by simpa only [Complex.ofReal_re] using hs)) =
      ∫ θ in Ioo (-Real.pi) Real.pi, g θ * huaPickrellAngularOnePointDensity s N hs θ / (2 * Real.pi) := by
  have h := integral_huaPickrellSignedRow_onePoint s N hs (g ∘ huaPickrellCayleyAngle)
    (hg.comp continuous_huaPickrellCayleyAngle.measurable) C (fun x => hC _)
  simp only [Function.comp_apply] at h
  rw [h]
  let F (θ : ℝ) := g θ * huaPickrellAngularOnePointDensity s N hs θ / (2 * Real.pi)
  have hc := integral_image_eq_integral_abs_deriv_smul
    (s := univ) MeasurableSet.univ
    (fun x _ => (hasDerivAt_huaPickrellCayleyAngle x).hasDerivWithinAt)
    injective_huaPickrellCayleyAngle.injOn F
  rw [image_univ, range_huaPickrellCayleyAngle, Measure.restrict_univ] at hc
  rw [hc]
  apply integral_congr_ae
  filter_upwards with x
  dsimp [F]
  rw [huaPickrellAngularOnePointDensity_cayleyAngle, abs_of_pos (by positivity : 0 < 2 / (1 + x ^ 2))]
  have hp := Real.pi_ne_zero
  field_simp

/-- The angular envelope in Qiu (28), (30). The variable is in the
principal interval, and the reference measure is (dθ/(2π)). -/
def huaPickrellAngularIntensityEnvelope (s : ℝ) (N : ℕ) (θ : ℝ) : ℝ :=
  (N : ℝ) + if s < 0 then
    (N : ℝ) ^ (1 + 2 * s) * ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (2 * s)
  else 0

def HuaPickrellAngularOnePointBound (s : ℝ) (hs : (-1 / 2 : ℝ) < s) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (θ : ℝ), θ ∈ Ioo (-Real.pi) Real.pi →
    huaPickrellAngularOnePointDensity s (n + 1) hs θ ≤
      C * huaPickrellAngularIntensityEnvelope s (n + 1) θ

private theorem angle_chord_rpow (x s : ℝ) :
    ‖1 + Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I)‖ ^ (2 * s) =
      (2 : ℝ) ^ (2 * s) * (1 + x ^ 2) ^ (-s) := by
  have h : 0 < 1 + x ^ 2 := by positivity
  rw [show Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I) = scalarCayley x from
      (scalarCayley_eq_exp_arctan x).symm,
    show (2 * s) = (↑(2 : ℕ) * s) by norm_num,
    Real.rpow_natCast_mul (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    normSq_one_add_scalarCayley, Real.div_rpow (by norm_num) h.le]
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num,
    ← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_neg h.le,
    ← div_eq_mul_inv]

/-- Qiu's angular pointwise envelope transports to the corresponding
raw real eigenvalue bound with the Cayley Jacobian. -/
theorem huaPickrellRealCayleyIntensityBound_of_angularOnePointBound (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (hAngular : HuaPickrellAngularOnePointBound s hs) :
    HuaPickrellRealCayleyIntensityBound s hs := by
  obtain ⟨C, hC, hBound⟩ := hAngular
  refine ⟨C / Real.pi, by positivity, fun n => ?_⟩
  filter_upwards with x
  let N : ℝ := (n + 1 : ℕ)
  let u : ℝ := 1 + x ^ 2
  have hu : 0 < u := by dsimp [u]; positivity
  have hEnv : huaPickrellAngularIntensityEnvelope s (n + 1) (huaPickrellCayleyAngle x) ≤
      u * huaPickrellCayleyIntensityEnvelope s (n + 1) x := by
    unfold huaPickrellAngularIntensityEnvelope huaPickrellCayleyIntensityEnvelope
    change N + (if s < 0 then N ^ (1 + 2 * s) *
      ‖1 + Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I)‖ ^ (2 * s) else 0) ≤
      u * (N / u + if s < 0 then N ^ (1 + 2 * s) * u ^ (-1 - s) else 0)
    rw [mul_add, mul_div_cancel₀ _ hu.ne']
    apply add_le_add le_rfl
    split_ifs with hneg
    · rw [angle_chord_rpow]
      have hFactor : (2 : ℝ) ^ (2 * s) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
      have hp : u ^ (-s) = u * u ^ (-1 - s) := by
        conv_rhs => arg 1; rw [← Real.rpow_one u]
        rw [← Real.rpow_add hu]
        congr 1
        ring
      calc
        _ ≤ N ^ (1 + 2 * s) * (1 * u ^ (-s)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hFactor (by positivity)) (by positivity)
        _ = _ := by rw [one_mul, hp]; ring
    · rw [mul_zero]
  have h := hBound n (huaPickrellCayleyAngle x) (cayleyAngle_mem_Ioo x)
  rw [huaPickrellAngularOnePointDensity_cayleyAngle] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left hEnv hC)
  change Real.pi * u * generalizedCauchyOnePointDensity s (n + 1) hs x ≤
    C * (u * huaPickrellCayleyIntensityEnvelope s (n + 1) x) at h'
  rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
  apply (mul_le_mul_iff_right₀ hu).mp
  calc
    _ = Real.pi * u * generalizedCauchyOnePointDensity s (n + 1) hs x := by ring
    _ ≤ C * (u * huaPickrellCayleyIntensityEnvelope s (n + 1) x) := h'
    _ = _ := by ring

/-- The finite small-square bound directly from Qiu's angular
pointwise envelope. -/
theorem huaPickrellFiniteSmallSquareBound_of_angularOnePointBound (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (hAngular : HuaPickrellAngularOnePointBound s hs) :
    HuaPickrellFiniteSmallSquareBound (s : ℂ) (by simpa only [Complex.ofReal_re] using hs) :=
  huaPickrellFiniteSmallSquareBound_of_realCayleyIntensityBound s hs
    (huaPickrellRealCayleyIntensityBound_of_angularOnePointBound s hs hAngular)

private theorem sum_rank_rpow_neg_le (N : ℕ) {p : ℝ} (hp : 0 < p) (hp₁ : p < 1) :
    (∑ j : Fin N, ((j.val + 2 : ℕ) : ℝ) ^ (-p)) ≤ (N : ℝ) ^ (1 - p) / (1 - p) := by
  have hAnti : AntitoneOn (fun t : ℝ => t ^ (-p)) (Ioc 0 (0 + (N : ℝ))) :=
    fun _ hx _ _ hxy => Real.rpow_le_rpow_of_nonpos hx.1 hxy (neg_nonpos.mpr hp.le)
  have hInt : IntegrableOn (fun t : ℝ => t ^ (-p)) (Icc 0 (0 + (N : ℝ))) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -p) |>.1
  have hSum := hAnti.sum_le_integral_of_integrableOn hInt
  simp only [zero_add] at hSum
  rw [integral_rpow (Or.inl (by linarith : -1 < -p)),
    Real.zero_rpow (by linarith : -p + 1 ≠ 0), sub_zero, show -p + 1 = 1 - p by ring] at hSum
  apply le_trans _ hSum
  rw [Fin.sum_univ_eq_sum_range (fun j => ((j + 2 : ℕ) : ℝ) ^ (-p))]
  apply Finset.sum_le_sum
  intro j _
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (neg_nonpos.mpr hp.le)
  exact_mod_cast (Nat.le_succ (j + 1))

private theorem one_add_rpow_le_two_rpow_mul {p y : ℝ} (hp : 0 ≤ p) (hy : 0 ≤ y) :
    (1 + y) ^ p ≤ (2 : ℝ) ^ p * (1 + y ^ p) := by
  have h : (1 : ℝ) + y ≤ 2 * max 1 y := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (Real.rpow_le_rpow (by positivity) h hp).trans ?_
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (le_trans zero_le_one (le_max_left _ _))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total y 1 with hy₁ | hy₁
  · rw [max_eq_left hy₁, Real.one_rpow]
    linarith [Real.rpow_nonneg hy p]
  · rw [max_eq_right hy₁]
    linarith

/-- The negative-real-parameter sum estimate used from Qiu (27) to
(30). The factor (1/(1-p)) is the primitive of the integrable power
at the origin, where (p=-2sin(0,1)). -/
private theorem sum_cayley_angular_terms_le (N : ℕ) {D p : ℝ} (hD : 0 < D)
    (hp : 0 < p) (hp₁ : p < 1) :
    (∑ j : Fin N, (1 + 1 / (((j.val + 2 : ℕ) : ℝ) * D)) ^ p) ≤
      ((2 : ℝ) ^ p / (1 - p)) * ((N : ℝ) + (N : ℝ) ^ (1 - p) * D ^ (-p)) := by
  have h₁ : 0 < 1 - p := by linarith
  calc
    _ ≤ ∑ j : Fin N, (2 : ℝ) ^ p * (1 + D ^ (-p) * ((j.val + 2 : ℕ) : ℝ) ^ (-p)) := by
      apply Finset.sum_le_sum
      intro j _
      have hj : (0 : ℝ) ≤ (j.val + 2 : ℕ) := by positivity
      have hPow : (1 / (((j.val + 2 : ℕ) : ℝ) * D)) ^ p =
          D ^ (-p) * ((j.val + 2 : ℕ) : ℝ) ^ (-p) := by
        rw [one_div, Real.inv_rpow (mul_nonneg hj hD.le), ← Real.rpow_neg (mul_nonneg hj hD.le),
          Real.mul_rpow hj hD.le, mul_comm]
      rw [← hPow]
      exact one_add_rpow_le_two_rpow_mul hp.le (by positivity)
    _ = (2 : ℝ) ^ p * ((N : ℝ) +
        D ^ (-p) * ∑ j : Fin N, ((j.val + 2 : ℕ) : ℝ) ^ (-p)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ (2 : ℝ) ^ p * ((N : ℝ) + D ^ (-p) * ((N : ℝ) ^ (1 - p) / (1 - p))) := by
      gcongr
      exact sum_rank_rpow_neg_le N hp hp₁
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ h₁]
      have hNp : (N : ℝ) * (1 - p) ≤ (N : ℝ) := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1 - p ≤ 1 by linarith)
          (by positivity : 0 ≤ (N : ℝ))
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul, mul_assoc, div_mul_cancel₀ _ h₁.ne']
      exact add_le_add hNp (by rw [mul_comm])

/-- Qiu (24) and the weighted Golinskii upper bound (27) for the same
orthogonal polynomials. A normalization factor for the circular weight
can be absorbed into the polynomials and the upper-bound constant. -/
def HuaPickrellAngularPolynomialUpperBound (s : ℝ) (hs : (-1 / 2 : ℝ) < s) : Prop :=
  ∃ (P : ℕ → Polynomial ℂ) (C : ℝ), 0 ≤ C ∧
    (∀ (n : ℕ) (θ : ℝ), θ ∈ Ioo (-Real.pi) Real.pi →
      huaPickrellAngularOnePointDensity s (n + 1) hs θ =
        ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (2 * s) *
          ∑ j : Fin (n + 1), ‖(P j.val).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2) ∧
    ∀ (j : ℕ) (θ : ℝ), θ ∈ Ioo (-Real.pi) Real.pi →
      ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (2 * s) *
          ‖(P j).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
        C * (1 + 1 / (((j + 2 : ℕ) : ℝ) * ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖)) ^ (-2 * s)

/-- The sum of the bounds in Qiu (27) is the angular first-intensity
bound (28), (30), for the two real parameter ranges. -/
theorem huaPickrellAngularOnePointBound_of_polynomialUpperBound
    (s : ℝ) (hs : (-1 / 2 : ℝ) < s)
    (hPolynomial : HuaPickrellAngularPolynomialUpperBound s hs) :
    HuaPickrellAngularOnePointBound s hs := by
  obtain ⟨P, C, hC, hIntensity, hUpper⟩ := hPolynomial
  have hDpos (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
      0 < ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ := by
    rw [← scalarCayley_tan_half_principal θ hθ]
    exact norm_pos_iff.mpr (one_add_scalarCayley_ne_zero _)
  by_cases hneg : s < 0
  · have hp : 0 < -2 * s := by linarith
    have hp₁ : -2 * s < 1 := by linarith
    refine ⟨C * ((2 : ℝ) ^ (-2 * s) / (1 - (-2 * s))), by positivity, ?_⟩
    intro n θ hθ
    let D := ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖
    rw [hIntensity n θ hθ, Finset.mul_sum]
    calc
      _ ≤ ∑ j : Fin (n + 1), C * (1 + 1 / (((j.val + 2 : ℕ) : ℝ) * D)) ^ (-2 * s) :=
        Finset.sum_le_sum (fun j _ => hUpper j.val θ hθ)
      _ ≤ C * (((2 : ℝ) ^ (-2 * s) / (1 - (-2 * s))) *
          ((n + 1 : ℕ) + ((n + 1 : ℕ) : ℝ) ^ (1 - (-2 * s)) * D ^ (-(-2 * s)))) := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_cayley_angular_terms_le (n + 1) (hDpos θ hθ) hp hp₁) hC
      _ = _ := by
        unfold huaPickrellAngularIntensityEnvelope
        simp only [ite_eq_left hneg, ← mul_assoc, sub_neg_eq_add, neg_neg, neg_mul, neg_neg, D]
  · refine ⟨C, hC, ?_⟩
    intro n θ hθ
    let D := ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖
    have hD : 0 < D := hDpos θ hθ
    have hpow (j : ℕ) : (1 + 1 / (((j + 2 : ℕ) : ℝ) * D)) ^ (-2 * s) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by
        have h : 0 ≤ 1 / (((j + 2 : ℕ) : ℝ) * D) := by positivity
        linarith) (by linarith [le_of_not_gt hneg])
    rw [hIntensity n θ hθ, Finset.mul_sum]
    calc
      _ ≤ ∑ j : Fin (n + 1), C := by
        apply Finset.sum_le_sum
        intro j _
        exact (hUpper j.val θ hθ).trans
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hpow j.val) hC)
      _ = _ := by
        simp only [huaPickrellAngularIntensityEnvelope, ite_eq_right hneg, add_zero, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

section HaarBase

open Matrix
open MatrixBougerol.ChamberDensity MatrixBougerol.HuaPickrellMatrix MatrixBougerol.HuaPickrellIntegrability
open scoped BoundedContinuousFunction Matrix.Norms.L2Operator

private theorem matrixWeight_zero_eq_hermitianDeterminantWeight
    (N : ℕ) (H : HermitianMatrix N) :
    matrixWeight 0 N H = hermitianDeterminantWeight 0 (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian := by
  rw [matrixWeight_eq_prod, hermitianDeterminantWeight, det_one_add_sq_of_isHermitian _ H.isHermitian,
    Complex.ofReal_re, zero_add, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
  apply Finset.prod_congr rfl
  intro i _
  have h := scalarWeight_ofReal 0 N (H.isHermitian.eigenvalues i)
  simpa only [Complex.ofReal_zero, zero_add, cauchyWeight] using h

/-- The receiving finite matrix equilibrium at zero parameter is the
checked Cauchy base law whose Cayley image is normalized unitary Haar. -/
theorem huaPickrellMatrixMeasure_zero_eq_cauchyBase (N : ℕ) :
    matrixMeasure 0 N (by norm_num) = hermitianCauchyBaseMeasure N := by
  have hWeight : matrixWeight 0 N = fun H : HermitianMatrix N =>
      hermitianDeterminantWeight 0 (H : Matrix (Fin N) (Fin N) ℂ) H.isHermitian :=
    funext (matrixWeight_zero_eq_hermitianDeterminantWeight N)
  have hNormal : matrixNormalizer 0 N = printedCauchyMatrixNormalizer 0 N := by
    apply (ENNReal.ofReal_eq_ofReal_iff (matrixNormalizer_pos 0 N (by norm_num)).le
      (printedCauchyMatrixNormalizer_zero_pos N).le).mp
    rw [← lintegral_matrixWeight 0 N (by norm_num), hWeight, lintegral_hermitianDeterminantWeight_zero]
  simp only [matrixMeasure, matrixDensity, hermitianCauchyBaseMeasure, hermitianCauchyBaseDensity,
    hWeight, hNormal, hermitianDeterminantWeight, zero_add]

private def unitaryDiagonalStarAlgHom (N : ℕ) :
    (Fin N → ℂ) →⋆ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ where
  __ := diagonalAlgHom (n := Fin N) (α := ℂ) ℂ
  map_star' x := by
    change diagonal (star x) = star (diagonal x)
    rw [star_eq_conjTranspose, diagonal_conjTranspose]

private theorem cfc_complex_diagonal (N : ℕ) (f : ℂ → ℂ) (hf : Continuous f) (d : Fin N → ℂ) :
    cfc f (diagonal d) = diagonal (fun i => f (d i)) := by
  let φ := unitaryDiagonalStarAlgHom N
  have hc : Continuous φ := by
    change Continuous (fun d : Fin N → ℂ => diagonal d)
    fun_prop
  have hd : IsStarNormal (φ d) := by
    change IsStarNormal (diagonal d)
    constructor
    change star (diagonal d) * diagonal d = diagonal d * star (diagonal d)
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hp : IsStarNormal d := by
    constructor
    exact mul_comm _ _
  have h := φ.map_cfc f d hf.continuousOn hc hp hd
  change diagonal (cfc f d) = cfc f (diagonal d) at h
  rw [← h, cfc_map_pi (S := ℂ) f d hf.continuousOn hp]
  congr 1
  funext i
  simpa using cfc_algebraMap (R := ℂ) (A := ℂ) (d i) f

private def unitaryTraceTest (N : ℕ) (F : ℂ → ℝ) (U : unitaryGroup (Fin N) ℂ) : ℝ :=
  (trace (cfc (fun z : ℂ => (F z : ℂ)) (U : Matrix (Fin N) (Fin N) ℂ))).re

private theorem continuous_unitaryTraceTest (N : ℕ) {F : ℂ → ℝ} (hF : Continuous F) :
    Continuous (unitaryTraceTest N F) := by
  have h : Continuous (fun U : unitaryGroup (Fin N) ℂ =>
      cfc (fun z : ℂ => (F z : ℂ)) (U : Matrix (Fin N) (Fin N) ℂ)) :=
    Continuous.cfc_of_mem_nhdsSet _ (s := Set.univ) (by simp)
      continuous_subtype_val (fun U => isStarNormal_of_mem_unitary U.property)
      (Complex.continuous_ofReal.comp hF).continuousOn
  have ht : Continuous (trace : Matrix (Fin N) (Fin N) ℂ → ℂ) := by
    unfold trace
    fun_prop
  exact Complex.continuous_re.comp (ht.comp h)

private theorem unitaryTraceTest_eq_sum_of_diagonalization (N : ℕ)
    {F : ℂ → ℝ} (hF : Continuous F) (Q : unitaryGroup (Fin N) ℂ) (d : Fin N → ℂ)
    (U : unitaryGroup (Fin N) ℂ)
    (hU : (U : Matrix (Fin N) (Fin N) ℂ) = Unitary.conjStarAlgAut ℂ _ Q (diagonal d)) :
    unitaryTraceTest N F U = ∑ i : Fin N, F (d i) := by
  let φ := (Unitary.conjStarAlgAut ℂ _ Q).toStarAlgHom
  have hφ : Continuous φ := by
    change Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => Unitary.conjStarAlgAut ℂ _ Q A)
    simp only [Unitary.conjStarAlgAut_apply]
    fun_prop
  have hd : IsStarNormal (diagonal d) := by
    constructor
    change star (diagonal d) * diagonal d = diagonal d * star (diagonal d)
    simp only [star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext i
    exact mul_comm _ _
  have hNormal : IsStarNormal (φ (diagonal d)) := by
    rw [show φ (diagonal d) = (U : Matrix (Fin N) (Fin N) ℂ) from hU.symm]
    exact isStarNormal_of_mem_unitary U.property
  have he := φ.map_cfc (fun z : ℂ => (F z : ℂ)) (diagonal d)
    (Complex.continuous_ofReal.comp hF).continuousOn hφ hd hNormal
  have hf : Continuous fun z : ℂ => (F z : ℂ) := Complex.continuous_ofReal.comp hF
  unfold unitaryTraceTest
  rw [hU, ← show φ (cfc (fun z : ℂ => (F z : ℂ)) (diagonal d)) =
      cfc (fun z : ℂ => (F z : ℂ)) (Unitary.conjStarAlgAut ℂ _ Q (diagonal d)) from he,
    cfc_complex_diagonal N _ hf]
  change (trace (Unitary.conjStarAlgAut ℂ _ Q (diagonal (fun i => (F (d i) : ℂ))))).re = _
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal]
  simp

private abbrev CayleyAngleCircle := AddCircle (2 * Real.pi)

local instance : Fact (0 < (2 * Real.pi : ℝ)) := ⟨by positivity⟩

private def cayleyCircleScalar (θ : CayleyAngleCircle) : ℂ := AddCircle.toCircle θ

private theorem continuous_cayleyCircleScalar : Continuous cayleyCircleScalar :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private theorem cayleyCircleScalar_add (θ φ : CayleyAngleCircle) :
    cayleyCircleScalar (θ + φ) = cayleyCircleScalar θ * cayleyCircleScalar φ := by
  simp only [cayleyCircleScalar, AddCircle.toCircle_add, Circle.coe_mul]

private def cayleyScalarRotation (N : ℕ) (θ : CayleyAngleCircle) : unitaryGroup (Fin N) ℂ :=
  diagonalUnitaryHom N (fun _ =>
    scalarUnitaryOfNormSq (cayleyCircleScalar θ) (Circle.normSq_coe (AddCircle.toCircle θ)))

private theorem continuous_cayleyScalarRotation (N : ℕ) : Continuous (cayleyScalarRotation N) := by
  apply Continuous.subtype_mk
  change Continuous (fun θ : CayleyAngleCircle => diagonal (fun _ : Fin N => cayleyCircleScalar θ))
  exact (continuous_pi (fun _ => continuous_cayleyCircleScalar)).matrix_diagonal

private theorem cayleyCircleScalar_surjective_of_unitary (u : unitary ℂ) :
    ∃ θ : CayleyAngleCircle, cayleyCircleScalar θ = (u : ℂ) := by
  let z : Circle := ⟨(u : ℂ), by
    change (u : ℂ) ∈ Metric.sphere 0 1
    exact mem_sphere_zero_iff_norm.mpr (CStarRing.norm_coe_unitary u)⟩
  obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := 2 * Real.pi) (by positivity)).surjective z
  refine ⟨θ, ?_⟩
  rw [AddCircle.homeomorphCircle_apply] at hθ
  exact congrArg Subtype.val hθ

private theorem unitaryTraceTest_cayleyRotation (N : ℕ) {F : ℂ → ℝ} (hF : Continuous F)
    (U Q : unitaryGroup (Fin N) ℂ) (z : Fin N → unitary ℂ)
    (hU : U = Q * diagonalUnitaryHom N z * star Q) (θ : CayleyAngleCircle) :
    unitaryTraceTest N F (cayleyScalarRotation N θ * U) =
      ∑ i : Fin N, F (cayleyCircleScalar θ * (z i : ℂ)) := by
  apply unitaryTraceTest_eq_sum_of_diagonalization N hF Q
  change (cayleyScalarRotation N θ : Matrix (Fin N) (Fin N) ℂ) *
    (U : Matrix (Fin N) (Fin N) ℂ) = _
  unfold cayleyScalarRotation
  rw [diagonalUnitaryHom_const_mul]
  have hUV : (U : Matrix (Fin N) (Fin N) ℂ) =
      Unitary.conjStarAlgAut ℂ _ Q (diagonal (fun i => (z i : ℂ))) := by
    rw [hU, Unitary.conjStarAlgAut_apply]
    rfl
  change cayleyCircleScalar θ • (U : Matrix (Fin N) (Fin N) ℂ) = _
  rw [hUV, ← map_smul]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [hij, Matrix.smul_apply]

/-- The first spectral intensity of normalized unitary Haar is the rank
times normalized scalar Haar, using invariance under scalar rotation. -/
private theorem integral_unitaryTraceTest_haar (N : ℕ) {F : ℂ → ℝ} (hF : Continuous F) :
    (∫ U, unitaryTraceTest N F U ∂cayleyBaseMeasure N) =
      (N : ℝ) * ∫ θ : CayleyAngleCircle, F (cayleyCircleScalar θ) ∂AddCircle.haarAddCircle := by
  let μ := cayleyBaseMeasure N
  let ν : Measure CayleyAngleCircle := AddCircle.haarAddCircle
  let G (θ : CayleyAngleCircle) (U : unitaryGroup (Fin N) ℂ) :=
    unitaryTraceTest N F (cayleyScalarRotation N θ * U)
  have hG : Continuous (Function.uncurry G) := by
    exact (continuous_unitaryTraceTest N hF).comp
      (((continuous_cayleyScalarRotation N).comp continuous_fst).mul continuous_snd)
  have hInt : Integrable (Function.uncurry G) (ν.prod μ) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hθ (θ : CayleyAngleCircle) : (∫ U, G θ U ∂μ) = ∫ U, unitaryTraceTest N F U ∂μ :=
    integral_mul_left_eq_self (μ := μ) (unitaryTraceTest N F) (cayleyScalarRotation N θ)
  have hU (U : unitaryGroup (Fin N) ℂ) :
      (∫ θ : CayleyAngleCircle, G θ U ∂ν) =
        (N : ℝ) * ∫ θ : CayleyAngleCircle, F (cayleyCircleScalar θ) ∂ν := by
    obtain ⟨Q, z, h⟩ := exists_unitary_diagonalization U
    choose φ hφ using fun i => cayleyCircleScalar_surjective_of_unitary (z i)
    have hSum (θ : CayleyAngleCircle) : G θ U = ∑ i : Fin N, F (cayleyCircleScalar (θ + φ i)) := by
      unfold G
      rw [unitaryTraceTest_cayleyRotation N hF U Q z h θ]
      simp only [cayleyCircleScalar_add, hφ]
    simp_rw [hSum]
    rw [integral_finsetSum]
    · simp_rw [integral_add_right_eq_self (μ := ν) (fun θ => F (cayleyCircleScalar θ))]
      simp [nsmul_eq_mul]
    · intro i _
      apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
      exact (hF.comp continuous_cayleyCircleScalar).comp (continuous_id.add continuous_const)
  change _ = (N : ℝ) * ∫ θ : CayleyAngleCircle, F (cayleyCircleScalar θ) ∂ν
  calc
    (∫ U, unitaryTraceTest N F U ∂μ) = ∫ θ, ∫ U, G θ U ∂μ ∂ν := by simp_rw [hθ]; simp
    _ = ∫ U, ∫ θ, G θ U ∂ν ∂μ := integral_integral_swap hInt
    _ = _ := by simp_rw [hU]; simp

private theorem unitaryTraceTest_hermitianCayley (N : ℕ) {F : ℂ → ℝ} (hF : Continuous F)
    (H : HermitianMatrix N) :
    unitaryTraceTest N F (hermitianCayley H) =
      ∑ i : Fin N, F (scalarCayley (H.isHermitian.eigenvalues i)) := by
  apply unitaryTraceTest_eq_sum_of_diagonalization N hF H.isHermitian.eigenvectorUnitary
  change hermitianCayleyMatrix H = _
  rw [hermitianCayleyMatrix_eq_cfc, hermitianComplexCFC_spectral]

private theorem continuous_cayleyScalar : Continuous scalarCayley := by
  unfold scalarCayley
  exact (continuous_const.sub Complex.continuous_ofReal).div
    (continuous_const.add Complex.continuous_ofReal) scalarCayley_denominator_ne_zero

private theorem integral_cayleyTraceTest_eq_generalizedCauchy (N : ℕ) (F : ℂ →ᵇ ℝ) :
    (∫ U, unitaryTraceTest N F U ∂cayleyBaseMeasure N) =
      ∫ x : ℝ, F (scalarCayley x) * generalizedCauchyOnePointDensity 0 N (by norm_num) x := by
  let G := unitaryTraceTest N F ∘ (@hermitianCayley N)
  have hG : Measurable G := ((continuous_unitaryTraceTest N F.continuous).comp
    (continuous_hermitianCayley N)).measurable
  have hClass : HermitianClassFunction G := by
    intro Q H
    change unitaryTraceTest N F (hermitianCayley (hermitianConjugate Q H)) =
      unitaryTraceTest N F (hermitianCayley H)
    rw [unitaryTraceTest_hermitianCayley N F.continuous, unitaryTraceTest_hermitianCayley N F.continuous]
    have he := ((hermitianConjugate Q H).isHermitian.eigenvalues_eq_eigenvalues_iff
      H.isHermitian).mpr (charpoly_hermitianConjugate Q H)
    rw [he]
  have hDiag (x : Fin N → ℝ) : G (hermitianDiagonal x) = ∑ i : Fin N, F (scalarCayley (x i)) := by
    change unitaryTraceTest N F (hermitianCayley (hermitianDiagonal x)) = _
    apply unitaryTraceTest_eq_sum_of_diagonalization N F.continuous 1
    change hermitianCayleyMatrix (hermitianDiagonal x) = _
    rw [hermitianCayleyMatrix_diagonal, Unitary.conjStarAlgAut_apply]
    simp
  have hMap := map_matrixMeasure_classStatistic 0 N (by norm_num) G hG hClass
  have hDensity : labeledEigenvalueDensity 0 N (by norm_num) =
      generalizedCauchyEigenvalueDensity 0 N (by norm_num) := by
    funext x
    change eigenvalueWeight ((0 : ℝ) : ℂ) N x /
      (∫ y : Fin N → ℝ, eigenvalueWeight ((0 : ℝ) : ℂ) N y) = _
    rw [eigenvalueWeight_ofReal_eq_cauchyDensity 0 N (by norm_num),
      integral_eigenvalueWeight_ofReal 0 N (by norm_num), mul_div_cancel_left₀
        _ (generalizedCauchyEigenvalueNormalizer_pos 0 N (by norm_num)).ne']
  have hLabel : labeledEigenvalueMeasure 0 N (by norm_num) =
      generalizedCauchyEigenvalueMeasure 0 N (by norm_num) := by
    unfold labeledEigenvalueMeasure generalizedCauchyEigenvalueMeasure
    rw [hDensity]
  have hSym : Measurable (fun x : Fin N → ℝ => G (hermitianDiagonal x)) :=
    hG.comp (measurable_hermitianDiagonal N)
  have hGen : Measurable (generalizedCauchyEigenvalueDensity 0 N (by norm_num)) := by
    rw [← hDensity]
    exact (continuous_labeledEigenvalueDensity 0 N (by norm_num)).measurable
  rw [cayleyBaseMeasure, integral_map (continuous_hermitianCayley N).measurable.aemeasurable
    (continuous_unitaryTraceTest N F.continuous).aestronglyMeasurable]
  change (∫ H, G H ∂hermitianCauchyBaseMeasure N) = _
  have hi : (∫ H, G H ∂matrixMeasure 0 N (by norm_num)) =
      ∫ x, G (hermitianDiagonal x) ∂labeledEigenvalueMeasure 0 N (by norm_num) := by
    calc
      _ = ∫ y, (id : ℝ → ℝ) y ∂(matrixMeasure 0 N (by norm_num)).map G := by
        simpa only [id_eq] using
          (integral_map (μ := matrixMeasure 0 N (by norm_num)) hG.aemeasurable
            continuous_id.aestronglyMeasurable).symm
      _ = _ := by
        rw [hMap]
        simpa only [id_eq] using
          (integral_map (μ := labeledEigenvalueMeasure 0 N (by norm_num)) hSym.aemeasurable
            continuous_id.aestronglyMeasurable)
  rw [← huaPickrellMatrixMeasure_zero_eq_cauchyBase N, hi, hLabel]
  unfold generalizedCauchyEigenvalueMeasure
  rw [integral_withDensity_eq_integral_toReal_smul hGen.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  calc
    _ = ∫ x : Fin N → ℝ, (∑ i : Fin N, F (scalarCayley (x i))) *
        generalizedCauchyEigenvalueDensity 0 N (by norm_num) x := by
      apply integral_congr_ae
      filter_upwards with x
      simp only [ENNReal.toReal_ofReal (generalizedCauchyEigenvalueDensity_nonneg 0 N (by norm_num) x),
        hDiag, smul_eq_mul, mul_comm]
    _ = _ := integral_statistic_generalizedCauchyEigenvalueDensity_of_bounded 0 N (by norm_num)
      (F ∘ scalarCayley) (F.continuous.comp continuous_cayleyScalar).aestronglyMeasurable ‖F‖
      (Eventually.of_forall fun x => F.norm_coe_le_norm (scalarCayley x))

private def cauchyHaarFirstDensity (N : ℕ) (x : ℝ) : ℝ :=
  (N : ℝ) / (Real.pi * (1 + x ^ 2))

private theorem cauchyHaarFirstDensity_nonneg (N : ℕ) (x : ℝ) :
    0 ≤ cauchyHaarFirstDensity N x := by
  unfold cauchyHaarFirstDensity
  positivity

private theorem continuous_cauchyHaarFirstDensity (N : ℕ) :
    Continuous (cauchyHaarFirstDensity N) := by
  unfold cauchyHaarFirstDensity
  exact continuous_const.div (by fun_prop) (fun _ => by positivity)

private theorem integrable_cauchyHaarFirstDensity (N : ℕ) :
    Integrable (cauchyHaarFirstDensity N) := by
  have h : cauchyHaarFirstDensity N = fun x => ((N : ℝ) / Real.pi) * (1 + x ^ 2)⁻¹ := by
    funext x
    unfold cauchyHaarFirstDensity
    rw [div_eq_mul_inv, _root_.mul_inv_rev, div_eq_mul_inv]
    ring
  rw [h]
  exact integrable_inv_one_add_sq.const_mul _

private theorem cayleyCircleScalar_mk (θ : ℝ) :
    cayleyCircleScalar (θ : CayleyAngleCircle) = Complex.exp ((θ : ℂ) * Complex.I) := by
  simp only [cayleyCircleScalar, AddCircle.toCircle_apply_mk]
  rw [div_self (by positivity : 2 * Real.pi ≠ 0), one_mul, Circle.coe_exp]

private theorem integral_scalarHaar_eq_cauchy (N : ℕ) (F : ℂ → ℝ) :
    ((N : ℝ) * ∫ θ : CayleyAngleCircle, F (cayleyCircleScalar θ) ∂AddCircle.haarAddCircle) =
      ∫ x : ℝ, F (scalarCayley x) * cauchyHaarFirstDensity N x := by
  rw [AddCircle.integral_haarAddCircle, ← AddCircle.integral_preimage (2 * Real.pi) (-Real.pi)
    (fun θ : CayleyAngleCircle => F (cayleyCircleScalar θ)),
    show -Real.pi + 2 * Real.pi = Real.pi by ring,
    ← restrict_Ioo_eq_restrict_Ioc]
  let g (θ : ℝ) := F (cayleyCircleScalar (θ : CayleyAngleCircle))
  have hc := integral_image_eq_integral_abs_deriv_smul
    (s := univ) MeasurableSet.univ
    (fun x _ => (hasDerivAt_huaPickrellCayleyAngle x).hasDerivWithinAt)
    injective_huaPickrellCayleyAngle.injOn g
  rw [image_univ, range_huaPickrellCayleyAngle, Measure.restrict_univ] at hc
  change (N : ℝ) * ((2 * Real.pi)⁻¹ * ∫ θ in Ioo (-Real.pi) Real.pi, g θ) = _
  rw [hc, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp [g, cauchyHaarFirstDensity]
  rw [abs_of_pos (by positivity : 0 < 2 / (1 + x ^ 2)), cayleyCircleScalar_mk,
    show Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I) = scalarCayley x from
      (scalarCayley_eq_exp_arctan x).symm]
  have hp := Real.pi_ne_zero
  field_simp

/-- At zero parameter the actual finite one-point intensity is exactly
rank times the standard Cauchy density. The proof uses the Weyl transport
and the scalar rotation invariance of the checked Cayley Haar law. -/
theorem huaPickrellZero_onePointDensity (N : ℕ) (x : ℝ) :
    generalizedCauchyOnePointDensity 0 N (by norm_num) x =
      (N : ℝ) / (Real.pi * (1 + x ^ 2)) := by
  let ρ := generalizedCauchyOnePointDensity 0 N (by norm_num)
  let ρ₀ := cauchyHaarFirstDensity N
  have hρ := integrable_generalizedCauchyOnePointDensity 0 N (by norm_num)
  have hρ₀ := integrable_cauchyHaarFirstDensity N
  have hCont : Continuous ρ := by
    change Continuous (generalizedCauchyOnePointDensity 0 N (by norm_num))
    unfold generalizedCauchyOnePointDensity cauchyWeight
    have hb : Continuous (fun y : ℝ => 1 + y ^ 2) := by fun_prop
    exact (generalizedCauchyKernelPolynomial 0 N (by norm_num)).continuous.mul
      (hb.rpow_const (fun y => Or.inl (ne_of_gt (by positivity : 0 < 1 + y ^ 2))))
  have hρm : Measurable ρ := hCont.measurable
  have hρ₀m : Measurable ρ₀ := (continuous_cauchyHaarFirstDensity N).measurable
  let μ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (ρ x))
  let μ₀ : Measure ℝ := volume.withDensity (fun x => ENNReal.ofReal (ρ₀ x))
  have hNonneg : ∀ x, 0 ≤ ρ x := generalizedCauchyOnePointDensity_nonneg 0 N (by norm_num)
  have hNonneg₀ : ∀ x, 0 ≤ ρ₀ x := cauchyHaarFirstDensity_nonneg N
  have : IsFiniteMeasure μ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ (Eventually.of_forall hNonneg)]
    exact ENNReal.ofReal_ne_top)
  have : IsFiniteMeasure μ₀ := isFiniteMeasure_withDensity (by
    rw [← ofReal_integral_eq_lintegral_ofReal hρ₀ (Eventually.of_forall hNonneg₀)]
    exact ENNReal.ofReal_ne_top)
  have hCY := continuous_cayleyScalar
  have hMap : μ.map scalarCayley = μ₀.map scalarCayley := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    rw [integral_map hCY.measurable.aemeasurable F.continuous.aestronglyMeasurable,
      integral_map hCY.measurable.aemeasurable F.continuous.aestronglyMeasurable]
    unfold μ μ₀
    rw [integral_withDensity_eq_integral_toReal_smul hρm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _,
      integral_withDensity_eq_integral_toReal_smul hρ₀m.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
    simp only [ENNReal.toReal_ofReal (hNonneg _), ENNReal.toReal_ofReal (hNonneg₀ _),
      smul_eq_mul, mul_comm (ρ _), mul_comm (ρ₀ _)]
    change (∫ x : ℝ, F (scalarCayley x) * ρ x) =
      ∫ x : ℝ, F (scalarCayley x) * ρ₀ x
    rw [← integral_cayleyTraceTest_eq_generalizedCauchy N F,
      integral_unitaryTraceTest_haar N F.continuous, integral_scalarHaar_eq_cauchy]
  have hEq : μ = μ₀ := (hCY.measurableEmbedding scalarCayley_injective).map_injective hMap
  have hEq' : ρ =ᵐ[(volume : Measure ℝ)] ρ₀ := by
    have hA : μ.rnDeriv volume =ᵐ[volume] (fun x => ENNReal.ofReal (ρ x)) :=
      Measure.rnDeriv_withDensity volume hρm.ennreal_ofReal
    have hB : μ₀.rnDeriv volume =ᵐ[volume] (fun x => ENNReal.ofReal (ρ₀ x)) :=
      Measure.rnDeriv_withDensity volume hρ₀m.ennreal_ofReal
    rw [hEq] at hA
    filter_upwards [hA.symm.trans hB] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (hNonneg y) (hNonneg₀ y)).mp hy
  exact congrFun ((hCont.ae_eq_iff_eq (μ := volume) (continuous_cauchyHaarFirstDensity N)).mp hEq') x

/-- Qiu's finite small-square estimate at the Haar base parameter. -/
theorem huaPickrellFiniteSmallSquareBound_zero :
    HuaPickrellFiniteSmallSquareBound 0 (by norm_num) := by
  have hInput : HuaPickrellRealCayleyIntensityBound 0 (by norm_num) := by
    refine ⟨1 / Real.pi, by positivity, fun n => ?_⟩
    filter_upwards with x
    rw [huaPickrellZero_onePointDensity, huaPickrellCayleyIntensityEnvelope,
      ite_eq_right (lt_irrefl 0), add_zero]
    have hp := Real.pi_ne_zero
    apply le_of_eq
    field_simp
  simpa only [Complex.ofReal_zero] using
    huaPickrellFiniteSmallSquareBound_of_realCayleyIntensityBound 0 (by norm_num) hInput

end HaarBase

section AngularPolynomials

open Polynomial Matrix
open scoped Matrix

private def angularCayleyPullback (m : ℕ) (P : ℂ[X]) : ℂ[X] :=
  ∑ j ∈ Finset.range (m + 1),
    C (P.coeff j) * (C Complex.I - X) ^ j * (C Complex.I + X) ^ (m - j)

private theorem natDegree_angularCayleyPullback_le (m : ℕ) (P : ℂ[X]) :
    (angularCayleyPullback m P).natDegree ≤ m := by
  unfold angularCayleyPullback
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h₁ : (C Complex.I - X).natDegree ≤ 1 :=
    natDegree_sub_le_of_le (show (C Complex.I).natDegree ≤ 1 by rw [natDegree_C]; decide)
      natDegree_X_le
  have h₂ : (C Complex.I + X).natDegree ≤ 1 :=
    natDegree_add_le_of_degree_le (show (C Complex.I).natDegree ≤ 1 by rw [natDegree_C]; decide)
      natDegree_X_le
  calc
    _ ≤ (C (P.coeff j) * (C Complex.I - X) ^ j).natDegree +
        ((C Complex.I + X) ^ (m - j)).natDegree := natDegree_mul_le
    _ ≤ (((C Complex.I - X) ^ j).natDegree) +
        ((C Complex.I + X) ^ (m - j)).natDegree :=
      Nat.add_le_add (natDegree_C_mul_le (P.coeff j) ((C Complex.I - X) ^ j)) le_rfl
    _ ≤ j * 1 + (m - j) * 1 :=
      add_le_add (natDegree_pow_le_of_le _ h₁) (natDegree_pow_le_of_le _ h₂)
    _ = m := by omega

private theorem eval_angularCayleyPullback (m : ℕ) (P : ℂ[X]) (hP : P.natDegree ≤ m) (x : ℝ) :
    (angularCayleyPullback m P).eval (x : ℂ) =
      (Complex.I + (x : ℂ)) ^ m * P.eval (scalarCayley x) := by
  rw [P.eval_eq_sum_range' (Nat.lt_succ_iff.mpr hP), Finset.mul_sum]
  unfold angularCayleyPullback
  simp only [eval_finsetSum, eval_mul, eval_C, eval_sub, eval_X, eval_add, eval_pow]
  apply Finset.sum_congr rfl
  intro j hj
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  unfold scalarCayley
  have hPow : (Complex.I + (x : ℂ)) ^ m =
      (Complex.I + (x : ℂ)) ^ (m - j) * (Complex.I + (x : ℂ)) ^ j := by
    rw [← pow_add, Nat.sub_add_cancel hjm]
  rw [div_pow, hPow]
  field_simp [scalarCayley_denominator_ne_zero x]

private def rawCayleyPolynomial (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (j : Fin N) : ℂ[X] :=
  (generalizedCauchyFinitePolynomial s N hs j).map Complex.ofRealHom

private theorem degree_rawCayleyPolynomial (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s) (j : Fin N) :
    (rawCayleyPolynomial s N hs j).degree = (j.val : WithBot ℕ) := by
  unfold rawCayleyPolynomial
  rw [degree_map_eq_of_injective Complex.ofReal_injective, degree_eq_natDegree
    (monic_generalizedCauchyFinitePolynomial s N hs j).ne_zero,
    natDegree_generalizedCauchyFinitePolynomial]

private theorem exists_rawCayleyPolynomial_expansion (s : ℝ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s)
    (P : ℂ[X]) (hP : P.natDegree < N) :
    ∃ c : Fin N → ℂ, ∑ i : Fin N, c i • rawCayleyPolynomial s N hs i = P := by
  let S : Polynomial.Sequence ℂ := ⟨fun j => if hj : j < N then
    rawCayleyPolynomial s N hs ⟨j, hj⟩ else X ^ j, by
      intro i
      by_cases hi : i < N
      · rw [dite_eq_left hi]
        exact degree_rawCayleyPolynomial s N hs ⟨i, hi⟩
      · rw [dite_eq_right hi, degree_X_pow]⟩
  have hSpan := S.span_degreeLT (m := N) (fun j _ =>
    isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (S.ne_zero j)))
  have hRange : Set.range (rawCayleyPolynomial s N hs) = S '' Set.Iio N := by
    ext q
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j.val, j.isLt, ?_⟩
      change (if hj : j.val < N then rawCayleyPolynomial s N hs ⟨j.val, hj⟩ else X ^ j.val) = _
      rw [dite_eq_left j.isLt]
    · rintro ⟨j, hj, rfl⟩
      have hj' : j < N := hj
      refine ⟨⟨j, hj'⟩, ?_⟩
      change _ = (if h : j < N then rawCayleyPolynomial s N hs ⟨j, h⟩ else X ^ j)
      rw [dite_eq_left hj']
  apply (Submodule.mem_span_range_iff_exists_fun ℂ).mp
  rw [hRange, hSpan, mem_degreeLT]
  exact degree_le_natDegree.trans_lt (by exact_mod_cast hP)

private theorem sum_norm_sq_eq_of_orthonormal_expansion {N : ℕ}
    (F G : Fin N → ℝ → ℂ) (A : Matrix (Fin N) (Fin N) ℂ)
    (hFInt : ∀ i j, Integrable (fun x => F i x * star (F j x)))
    (hF : ∀ i j, (∫ x, F i x * star (F j x)) = if i = j then 1 else 0)
    (hG : ∀ i j, (∫ x, G i x * star (G j x)) = if i = j then 1 else 0)
    (hRepr : ∀ i x, G i x = ∑ j : Fin N, A i j * F j x) (x : ℝ) :
    (∑ i : Fin N, ‖G i x‖ ^ 2) = ∑ i : Fin N, ‖F i x‖ ^ 2 := by
  classical
  have hGram : A * Aᴴ = 1 := by
    ext i j
    let g (a b : Fin N) (y : ℝ) := (A i a * star (A j b)) * (F a y * star (F b y))
    have hg (a b : Fin N) : Integrable (g a b) := (hFInt a b).const_mul _
    have he (y : ℝ) : G i y * star (G j y) = ∑ a : Fin N, ∑ b : Fin N, g a b y := by
      rw [hRepr i y, hRepr j y, star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      simp only [g, star_mul]
      ring
    have hIntEq := hG i j
    calc
      (A * Aᴴ) i j = ∑ a : Fin N, A i a * star (A j a) := by
        simp only [Matrix.mul_apply, conjTranspose_apply]
      _ = ∫ y, G i y * star (G j y) := by
        simp_rw [he]
        rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ fun b _ => hg a b)]
        apply Finset.sum_congr rfl
        intro a _
        rw [integral_finsetSum _ (fun b _ => hg a b)]
        simp only [g, integral_const_mul, hF, mul_ite, mul_one, mul_zero]
        simp
      _ = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
        rw [hIntEq, Matrix.one_apply]
  have hInv : Aᴴ * A = 1 := mul_eq_one_comm.mp hGram
  let U : Matrix (Fin N) (Fin 1) ℂ := Matrix.of (fun i _ => F i x)
  let V : Matrix (Fin N) (Fin 1) ℂ := Matrix.of (fun i _ => G i x)
  have hV : V = A * U := by
    ext i j
    exact hRepr i x
  have hProd : Vᴴ * V = Uᴴ * U := by
    rw [hV, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᴴ A U, hInv, Matrix.one_mul]
  have hSum := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ => (M 0 0).re) hProd
  change (∑ i : Fin N, star (G i x) * G i x).re =
    (∑ i : Fin N, star (F i x) * F i x).re at hSum
  simpa only [← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self, Complex.re_sum,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq] using hSum

/-- The unnormalized real angular weight in Qiu (24). Using this
weight amounts to multiplying the probability-normalized polynomials
by one constant depending only on the parameter. -/
def huaPickrellAngularPolynomialWeight (s θ : ℝ) : ℝ :=
  ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ ^ (2 * s)

/-- Orthogonality of the degree-indexed circle polynomials for the
Hua–Pickrell weight and principal angular measure `dθ/(2π)`. -/
def HuaPickrellAngularOrthonormalSequence (s : ℝ) (P : ℕ → ℂ[X]) : Prop :=
  (∀ j, (P j).degree = (j : WithBot ℕ)) ∧
    ∀ i j, (∫ θ in Ioo (-Real.pi) Real.pi,
      (P i).eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        star ((P j).eval (Complex.exp ((θ : ℂ) * Complex.I))) *
          ((huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) =
      if i = j then 1 else 0

def angularCayleyFeatureScale (s : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (2 : ℝ) ^ s / Real.sqrt Real.pi * Real.sqrt (cauchyWeight (s + (n + 1 : ℕ)) x)

def angularCayleyFeature (s : ℝ) (n : ℕ) (P : ℂ[X]) (x : ℝ) : ℂ :=
  (angularCayleyFeatureScale s n x : ℂ) * (Complex.I + (x : ℂ)) ^ n * P.eval (scalarCayley x)

private theorem normSq_cayleyDenominator (x : ℝ) :
    Complex.normSq (Complex.I + (x : ℂ)) = 1 + x ^ 2 := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.I_re, Complex.ofReal_re,
    Complex.add_im, Complex.I_im, Complex.ofReal_im, zero_add, add_zero]
  ring

private theorem angularCayleyFeatureScale_sq (s : ℝ) (n : ℕ) (x : ℝ) :
    angularCayleyFeatureScale s n x ^ 2 * (1 + x ^ 2) ^ n =
      (2 : ℝ) ^ (2 * s) / Real.pi * (1 + x ^ 2) ^ (-s - 1) := by
  have hPow : ((2 : ℝ) ^ s) ^ (2 : ℕ) = (2 : ℝ) ^ (2 * s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  unfold angularCayleyFeatureScale
  rw [mul_pow, div_pow, hPow, Real.sq_sqrt Real.pi_pos.le,
    Real.sq_sqrt (cauchyWeight_pos _ _).le, cauchyWeight, mul_assoc,
    ← Real.rpow_natCast (1 + x ^ 2) n, ← Real.rpow_add (by positivity : 0 < 1 + x ^ 2)]
  congr 2
  push_cast
  ring

theorem angularCayleyFeature_mul_star (s : ℝ) (n : ℕ) (P Q : ℂ[X]) (x : ℝ) :
    angularCayleyFeature s n P x * star (angularCayleyFeature s n Q x) =
      P.eval (scalarCayley x) * star (Q.eval (scalarCayley x)) *
        (((2 : ℝ) ^ (2 * s) / Real.pi * (1 + x ^ 2) ^ (-s - 1) : ℝ) : ℂ) := by
  let r := angularCayleyFeatureScale s n x
  let b := (Complex.I + (x : ℂ)) ^ n
  have hb : b * star b = (((1 + x ^ 2) ^ n : ℝ) : ℂ) := by
    rw [mul_comm, ← starRingEnd_apply, ← Complex.normSq_eq_conj_mul_self]
    simp only [b, map_pow, normSq_cayleyDenominator]
  unfold angularCayleyFeature
  change (r : ℂ) * b * P.eval (scalarCayley x) * star ((r : ℂ) * b * Q.eval (scalarCayley x)) = _
  calc
    _ = (P.eval (scalarCayley x) * star (Q.eval (scalarCayley x))) *
        (((r : ℂ) ^ 2) * (b * star b)) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    _ = _ := by rw [hb, ← Complex.ofReal_pow, ← Complex.ofReal_mul, angularCayleyFeatureScale_sq]

theorem cayleyAngularPair_integral (s : ℝ) (n : ℕ) (P Q : ℂ[X]) :
    (∫ θ in Ioo (-Real.pi) Real.pi,
      P.eval (Complex.exp ((θ : ℂ) * Complex.I)) *
        star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
          ((huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)) =
      ∫ x, angularCayleyFeature s n P x * star (angularCayleyFeature s n Q x) := by
  let g (θ : ℝ) := P.eval (Complex.exp ((θ : ℂ) * Complex.I)) *
    star (Q.eval (Complex.exp ((θ : ℂ) * Complex.I))) *
      ((huaPickrellAngularPolynomialWeight s θ / (2 * Real.pi) : ℝ) : ℂ)
  have hc := integral_image_eq_integral_abs_deriv_smul
    (s := univ) MeasurableSet.univ
    (fun x _ => (hasDerivAt_huaPickrellCayleyAngle x).hasDerivWithinAt)
    injective_huaPickrellCayleyAngle.injOn g
  rw [image_univ, range_huaPickrellCayleyAngle, Measure.restrict_univ] at hc
  change (∫ θ in Ioo (-Real.pi) Real.pi, g θ) = _
  rw [hc]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos (by positivity : 0 < 2 / (1 + x ^ 2)), angularCayleyFeature_mul_star]
  simp only [g]
  have he : Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I) = scalarCayley x :=
    (scalarCayley_eq_exp_arctan x).symm
  have hw : huaPickrellAngularPolynomialWeight s (huaPickrellCayleyAngle x) =
      (2 : ℝ) ^ (2 * s) * (1 + x ^ 2) ^ (-s) := angle_chord_rpow x s
  rw [hw, he, Complex.real_smul]
  have hBase : (1 + x ^ 2 : ℝ) ^ (-s - 1) =
      (1 + x ^ 2 : ℝ) ^ (-s) / (1 + x ^ 2) := by
    rw [Real.rpow_sub (by positivity), Real.rpow_one]
  rw [hBase]
  push_cast
  have hp : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hx : ((1 + x ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  field_simp

/-- Qiu (24) for the actual signed equilibrium: the Cayley pullback of
the degree-indexed angular orthonormal polynomials and the receiving
pseudo-Jacobi features are orthonormal bases of the same finite space. -/
theorem huaPickrellAngularOnePointDensity_eq_polynomial_sum (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (P : ℕ → ℂ[X]) (hP : HuaPickrellAngularOrthonormalSequence s P)
    (n : ℕ) (θ : ℝ) (hθ : θ ∈ Ioo (-Real.pi) Real.pi) :
    huaPickrellAngularOnePointDensity s (n + 1) hs θ =
      huaPickrellAngularPolynomialWeight s θ *
        ∑ j : Fin (n + 1), ‖(P j.val).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 := by
  have hDeg (i : Fin (n + 1)) : (P i.val).natDegree ≤ n := by
    rw [natDegree_eq_of_degree_eq_some (hP.1 i.val)]
    exact Nat.lt_succ_iff.mp i.isLt
  let F (j : Fin (n + 1)) (x : ℝ) := (huaPickrellFiniteFeature s (n + 1) hs j x : ℂ)
  let G (j : Fin (n + 1)) (x : ℝ) := angularCayleyFeature s n (P j.val) x
  choose c hc using fun i : Fin (n + 1) =>
    exists_rawCayleyPolynomial_expansion s (n + 1) hs (angularCayleyPullback n (P i.val))
      ((natDegree_angularCayleyPullback_le n (P i.val)).trans_lt (Nat.lt_succ_self n))
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ := Matrix.of (fun i j =>
    ((2 : ℝ) ^ s / Real.sqrt Real.pi : ℝ) * c i j *
      (Real.sqrt (generalizedCauchyFiniteNorm s (n + 1) hs j) : ℂ))
  have hRepr (i : Fin (n + 1)) (x : ℝ) : G i x = ∑ j : Fin (n + 1), A i j * F j x := by
    have hEval := congrArg (fun p : ℂ[X] => p.eval (x : ℂ)) (hc i)
    simp only [eval_finsetSum, eval_smul, smul_eq_mul,
      eval_angularCayleyPullback n (P i.val) (hDeg i)] at hEval
    unfold G angularCayleyFeature
    rw [mul_assoc, ← hEval, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hAj : A i j = ((2 : ℝ) ^ s / Real.sqrt Real.pi : ℝ) * c i j *
        (Real.sqrt (generalizedCauchyFiniteNorm s (n + 1) hs j) : ℂ) := rfl
    have hPol : (rawCayleyPolynomial s (n + 1) hs j).eval (x : ℂ) =
        Complex.ofReal ((generalizedCauchyFinitePolynomial s (n + 1) hs j).eval x) := by
      exact Polynomial.eval_map_apply Complex.ofRealHom x
    rw [hAj, hPol]
    simp only [F,
      huaPickrellFiniteFeature, angularCayleyFeatureScale, Complex.ofReal_mul, Complex.ofReal_inv]
    have hn : (Real.sqrt (generalizedCauchyFiniteNorm s (n + 1) hs j) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (generalizedCauchyFiniteNorm_pos s (n + 1) hs j))
    field_simp
  have hFP (i j : Fin (n + 1)) (x : ℝ) : F i x * star (F j x) =
      ((huaPickrellFiniteFeature s (n + 1) hs i x * huaPickrellFiniteFeature s (n + 1) hs j x : ℝ) : ℂ) := by
    simp only [F, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
  have hFInt (i j : Fin (n + 1)) : Integrable (fun x => F i x * star (F j x)) := by
    simp_rw [hFP]
    exact (integrable_huaPickrellFiniteFeature_mul s (n + 1) hs i j).ofReal
  have hF (i j : Fin (n + 1)) : (∫ x, F i x * star (F j x)) = if i = j then 1 else 0 := by
    simp_rw [hFP]
    rw [integral_complex_ofReal, integral_huaPickrellFiniteFeature_mul]
    split_ifs <;> norm_num
  have hG (i j : Fin (n + 1)) : (∫ x, G i x * star (G j x)) = if i = j then 1 else 0 := by
    have h := hP.2 i.val j.val
    rw [cayleyAngularPair_integral] at h
    simpa only [Fin.val_inj] using h
  have hθ' : θ ∈ range huaPickrellCayleyAngle := by rw [range_huaPickrellCayleyAngle]; exact hθ
  obtain ⟨x, rfl⟩ := hθ'
  have hz : Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I) = scalarCayley x :=
    (scalarCayley_eq_exp_arctan x).symm
  have hGsq (i : Fin (n + 1)) :
      ‖G i x‖ ^ 2 =
        ((2 : ℝ) ^ (2 * s) / Real.pi * (1 + x ^ 2) ^ (-s - 1)) *
          ‖(P i.val).eval (scalarCayley x)‖ ^ 2 := by
    have h := congrArg Complex.re (angularCayleyFeature_mul_star s n (P i.val) (P i.val) x)
    rw [mul_comm (angularCayleyFeature s n (P i.val) x), ← starRingEnd_apply,
      ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re,
      mul_comm ((P i.val).eval (scalarCayley x)), ← starRingEnd_apply,
      ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, mul_comm] at h
    exact h
  have hRawKernel : (∑ j : Fin (n + 1), ‖F j x‖ ^ 2) =
      generalizedCauchyOnePointDensity s (n + 1) hs x := by
    rw [← huaPickrellFiniteKernel_diagonal s (n + 1) hs x, huaPickrellFiniteKernel]
    simp only [F, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [pow_two]
  have hCoeff : Real.pi * (1 + x ^ 2) *
      ((2 : ℝ) ^ (2 * s) / Real.pi * (1 + x ^ 2) ^ (-s - 1)) =
      huaPickrellAngularPolynomialWeight s (huaPickrellCayleyAngle x) := by
    change _ = ‖1 + Complex.exp ((huaPickrellCayleyAngle x : ℂ) * Complex.I)‖ ^ (2 * s)
    rw [angle_chord_rpow, Real.rpow_sub (by positivity) (-s) 1, Real.rpow_one]
    have hπ := Real.pi_ne_zero
    field_simp
  rw [huaPickrellAngularOnePointDensity_cayleyAngle, ← hRawKernel,
    ← sum_norm_sq_eq_of_orthonormal_expansion F G A hFInt hF hG hRepr x]
  simp_rw [hGsq]
  rw [← Finset.mul_sum, ← mul_assoc, hCoeff, hz]

/-- The needed upper half of Golinskii's estimate in Qiu (26),
for the basis normalized against the unnormalized weight. -/
def HuaPickrellGolinskiiAngularUpperBound (s : ℝ) (P : ℕ → ℂ[X]) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℕ) (θ : ℝ), θ ∈ Ioo (-Real.pi) Real.pi →
    ‖(P j).eval (Complex.exp ((θ : ℂ) * Complex.I))‖ ≤
      C * (‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖ + 1 / ((j + 2 : ℕ) : ℝ)) ^ (-s)

/-- The real angular-polynomial input to Qiu's small-square bound.
Equation (24) is recovered in Lean from this intrinsic orthonormality
and the actual finite Hua–Pickrell density. -/
def HuaPickrellGolinskiiAngularInput (s : ℝ) : Prop :=
  ∃ P : ℕ → ℂ[X],
    HuaPickrellAngularOrthonormalSequence s P ∧ HuaPickrellGolinskiiAngularUpperBound s P

theorem huaPickrellAngularPolynomialUpperBound_of_golinskii (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (hGolinskii : HuaPickrellGolinskiiAngularInput s) :
    HuaPickrellAngularPolynomialUpperBound s hs := by
  obtain ⟨P, hP, C, hC, hBound⟩ := hGolinskii
  refine ⟨P, C ^ 2, sq_nonneg _, ?_, ?_⟩
  · exact huaPickrellAngularOnePointDensity_eq_polynomial_sum s hs P hP
  intro j θ hθ
  let D : ℝ := ‖1 + Complex.exp ((θ : ℂ) * Complex.I)‖
  let M : ℝ := (j + 2 : ℕ)
  have hD : 0 < D := by
    dsimp [D]
    rw [← scalarCayley_tan_half_principal θ hθ]
    exact norm_pos_iff.mpr (one_add_scalarCayley_ne_zero _)
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 0 < D + 1 / M := by positivity
  let z := Complex.exp ((θ : ℂ) * Complex.I)
  have hS : ‖(P j).eval z‖ ^ 2 ≤
      C ^ 2 * (D + 1 / M) ^ (-2 * s) := by
    have h := hBound j θ hθ
    change ‖(P j).eval z‖ ≤ C * (D + 1 / M) ^ (-s) at h
    have hExp : ((D + 1 / M) ^ (-s)) ^ (2 : ℕ) = (D + 1 / M) ^ (-2 * s) := by
      rw [← Real.rpow_natCast ((D + 1 / M) ^ (-s)) 2, ← Real.rpow_mul hB.le]
      congr 1
      push_cast
      ring
    calc
      _ ≤ (C * (D + 1 / M) ^ (-s)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
      _ = _ := by rw [mul_pow, hExp]
  have hRatio : 1 + 1 / (M * D) = (D + 1 / M) / D := by
    field_simp
  have hFactor : D ^ (2 * s) * (D + 1 / M) ^ (-2 * s) =
      (1 + 1 / (M * D)) ^ (-2 * s) := by
    rw [hRatio, Real.div_rpow hB.le hD.le, show -2 * s = -(2 * s) by ring,
      Real.rpow_neg hD.le, div_inv_eq_mul, mul_comm]
  change D ^ (2 * s) * ‖(P j).eval z‖ ^ 2 ≤ C ^ 2 * (1 + 1 / (M * D)) ^ (-2 * s)
  calc
    _ ≤ D ^ (2 * s) * (C ^ 2 * (D + 1 / M) ^ (-2 * s)) :=
      mul_le_mul_of_nonneg_left hS (by positivity)
    _ = C ^ 2 * (D ^ (2 * s) * (D + 1 / M) ^ (-2 * s)) := by ring
    _ = _ := by rw [hFactor]

theorem huaPickrellFiniteSmallSquareBound_of_golinskii (s : ℝ)
    (hs : (-1 / 2 : ℝ) < s) (hGolinskii : HuaPickrellGolinskiiAngularInput s) :
    HuaPickrellFiniteSmallSquareBound (s : ℂ) (by exact hs) :=
  huaPickrellFiniteSmallSquareBound_of_angularOnePointBound s hs
    (huaPickrellAngularOnePointBound_of_polynomialUpperBound s hs
      (huaPickrellAngularPolynomialUpperBound_of_golinskii s hs hGolinskii))

end AngularPolynomials

end ISDE
