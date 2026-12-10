module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! Explicit continuous division by a coordinate difference, using the fundamental theorem
of calculus along the segment from the coordinate-averaged state. -/

@[expose] public section

open Set MeasureTheory

namespace LaguerreGeneral.Internal

noncomputable def coordinateDifferenceDirection {n : ℕ} (i j : Fin n) : Fin n → ℝ :=
  Pi.single i 1 - Pi.single j 1

noncomputable def coordinateAverage {n : ℕ} (i j : Fin n) (x : Fin n → ℝ) : Fin n → ℝ :=
  x - ((x i - x j) / 2) • coordinateDifferenceDirection i j

noncomputable def coordinateHadamardQuotient {n : ℕ} (N : (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
    fderiv ℝ N (coordinateAverage i j x + t • (x - coordinateAverage i j x))
      (coordinateDifferenceDirection i j)

lemma coordinateAverage_continuous {n : ℕ} (i j : Fin n) :
    Continuous (coordinateAverage i j) := by
  unfold coordinateAverage
  fun_prop

lemma coordinateAverage_eq_coordinates {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (x : Fin n → ℝ) : coordinateAverage i j x i = coordinateAverage i j x j := by
  simp [coordinateAverage, coordinateDifferenceDirection, hij, Ne.symm hij]
  ring

lemma coordinateAverage_eq_self {n : ℕ} (i j : Fin n) (x : Fin n → ℝ)
    (hx : x i = x j) : coordinateAverage i j x = x := by
  simp [coordinateAverage, hx]

lemma coordinateAverage_coordinates {n : ℕ} (i j : Fin n) (hij : i ≠ j)
    (x : Fin n → ℝ) :
    coordinateAverage i j x i = (x i + x j) / 2 ∧
      coordinateAverage i j x j = (x i + x j) / 2 ∧
        ∀ k, k ≠ i → k ≠ j → coordinateAverage i j x k = x k := by
  constructor
  · simp [coordinateAverage, coordinateDifferenceDirection, hij]
    ring
  constructor
  · simp [coordinateAverage, coordinateDifferenceDirection, Ne.symm hij]
    ring
  · intro k hki hkj
    simp [coordinateAverage, coordinateDifferenceDirection, Pi.single_eq_of_ne hki,
      Pi.single_eq_of_ne hkj]

lemma coordinateHadamardQuotient_on_diagonal {n : ℕ} (N : (Fin n → ℝ) → ℝ)
    (i j : Fin n) (x : Fin n → ℝ) (hx : x i = x j) :
    coordinateHadamardQuotient N i j x =
      (1 / 2 : ℝ) * fderiv ℝ N x (coordinateDifferenceDirection i j) := by
  simp [coordinateHadamardQuotient, coordinateAverage_eq_self i j x hx]

lemma coordinateHadamardQuotient_continuous {n : ℕ} (N : (Fin n → ℝ) → ℝ)
    (hN : ContDiff ℝ 1 N) (i j : Fin n) :
    Continuous (coordinateHadamardQuotient N i j) := by
  have hd : Continuous (fderiv ℝ N) := hN.continuous_fderiv (by norm_num)
  have hc : Continuous (fun p : (Fin n → ℝ) × ℝ =>
      fderiv ℝ N (coordinateAverage i j p.1 + p.2 • (p.1 - coordinateAverage i j p.1))
        (coordinateDifferenceDirection i j)) := by
    exact (hd.comp ((coordinateAverage_continuous i j).comp continuous_fst |>.add
      (continuous_snd.smul (continuous_fst.sub
        ((coordinateAverage_continuous i j).comp continuous_fst))))).clm_apply continuous_const
  exact continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hc 0 1)

lemma coordinateHadamardQuotient_mul {n : ℕ} (N : (Fin n → ℝ) → ℝ)
    (hN : ContDiff ℝ 1 N) (i j : Fin n) (hij : i ≠ j)
    (hzero : ∀ x, x i = x j → N x = 0) (x : Fin n → ℝ) :
    N x = (x i - x j) * coordinateHadamardQuotient N i j x := by
  let m := coordinateAverage i j x
  let d := x - m
  have hd : Continuous (fderiv ℝ N) := hN.continuous_fderiv (by norm_num)
  have hc : Continuous (fun t : ℝ => fderiv ℝ N (m + t • d) d) := by fun_prop
  have hder (t : ℝ) : HasDerivAt (fun s : ℝ => N (m + s • d))
      (fderiv ℝ N (m + t • d) d) t := by
    apply (hN.differentiable (by norm_num) (m + t • d)).hasFDerivAt.comp_hasDerivAt t
    simpa using ((hasDerivAt_id t).smul_const d |>.const_add m)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hder t) (hc.intervalIntegrable 0 1)
  have hend : m + (1 : ℝ) • d = x := by dsimp [d]; simp
  have hmzero : N m = 0 := hzero m (coordinateAverage_eq_coordinates i j hij x)
  have hdir : d = ((x i - x j) / 2) • coordinateDifferenceDirection i j := by
    dsimp [d, m, coordinateAverage]
    abel
  rw [hend] at hftc
  simp only [zero_smul, add_zero, hmzero, sub_zero] at hftc
  have heq (t : ℝ) : fderiv ℝ N (m + t • d) d =
      ((x i - x j) / 2) * fderiv ℝ N (m + t • d) (coordinateDifferenceDirection i j) := by
    calc
      _ = fderiv ℝ N (m + t • d) (((x i - x j) / 2) • coordinateDifferenceDirection i j) :=
        congrArg (fderiv ℝ N (m + t • d)) hdir
      _ = _ := by simp
  simp_rw [heq] at hftc
  rw [intervalIntegral.integral_const_mul] at hftc
  dsimp [coordinateHadamardQuotient]
  rw [← hftc]
  dsimp [m, d]
  ring

lemma coordinateHadamardQuotient_eq_div {n : ℕ} (N : (Fin n → ℝ) → ℝ)
    (hN : ContDiff ℝ 1 N) (i j : Fin n) (hij : i ≠ j)
    (hzero : ∀ x, x i = x j → N x = 0) (x : Fin n → ℝ) (hx : x i ≠ x j) :
    coordinateHadamardQuotient N i j x = N x / (x i - x j) := by
  rw [coordinateHadamardQuotient_mul N hN i j hij hzero x]
  field_simp [sub_ne_zero.mpr hx]

end LaguerreGeneral.Internal
