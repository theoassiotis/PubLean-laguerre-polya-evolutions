import CauchyMoments.GammaRatioLimit
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The Jacobi norm asymptotic used by Golinskii's application of Szegő.
The scalar proof uses the pinned Euler-Gamma ratio. The connection to the
actual orthogonal norm is the classical Jacobi Gamma norm formula. -/

open Filter Set
open scoped Topology

namespace ISDE

private noncomputable def gammaScaledRatio (a : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma ((n : ℝ)+a) / (Real.Gamma (n : ℝ) * (n : ℝ)^a)

private theorem tendsto_gammaScaledRatio (a : ℝ) (ha : -1 < a) :
    Tendsto (gammaScaledRatio a) atTop (𝓝 1) := by
  have h := (CauchyMoments.tendsto_realGamma_ratio (a+1) (by linarith)).mul
    (tendsto_natCast_div_add_atTop a :
      Tendsto (fun n : ℕ => (n : ℝ)/((n : ℝ)+a)) atTop (𝓝 1))
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hN
  have hNadd : 0 < (n : ℝ)+a := by linarith
  unfold gammaScaledRatio
  rw [show (n : ℝ)+(a+1) = ((n : ℝ)+a)+1 by ring,
    Real.Gamma_add_one hNadd.ne', Real.rpow_add_one hN₀.ne']
  have hG := (Real.Gamma_pos_of_pos hN₀).ne'
  have hp := (Real.rpow_pos_of_pos hN₀ a).ne'
  field_simp [hN₀.ne', hNadd.ne', hG, hp]

/-- The Gamma expression for the unnormalized classical Jacobi squared
norm on the interval [-1,1]. -/
noncomputable def classicalJacobiGammaSqNorm (a b : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ)^(a+b+1) * Real.Gamma ((n : ℝ)+a+1) * Real.Gamma ((n : ℝ)+b+1) /
    ((2*(n : ℝ)+a+b+1) * Real.Gamma ((n : ℝ)+1) * Real.Gamma ((n : ℝ)+a+b+1))

theorem classicalJacobiGammaSqNorm_pos (a b : ℝ) (ha : -1 < a) (hb : -1 < b)
    (n : ℕ) (hn : 0 < n) :
    0 < classicalJacobiGammaSqNorm a b n := by
  have hN : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold classicalJacobiGammaSqNorm
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith)))

/-- The exact Jacobi norm scale used to normalize Szegő's bound. -/
theorem tendsto_mul_classicalJacobiGammaSqNorm (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    Tendsto (fun n : ℕ => (n : ℝ) * classicalJacobiGammaSqNorm a b n)
      atTop (𝓝 ((2 : ℝ)^(a+b))) := by
  let c := a+b+1
  have ha₀ := tendsto_gammaScaledRatio (a+1) (by linarith)
  have hb₀ := tendsto_gammaScaledRatio (b+1) (by linarith)
  have h₁ := tendsto_gammaScaledRatio 1 (by norm_num)
  have hc := tendsto_gammaScaledRatio c (by dsimp [c]; linarith)
  have hratio := (ha₀.mul hb₀).div (h₁.mul hc) (by norm_num : (1 : ℝ)*1 ≠ 0)
  have hlin := tendsto_natCast_div_add_atTop (c/2)
  have ht := (hlin.mul hratio).const_mul ((2 : ℝ)^(a+b))
  simp only [div_one, mul_one] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  let t : ℝ := n
  have hN : 1 ≤ t := by
    change (1 : ℝ) ≤ (n : ℝ)
    exact_mod_cast (Nat.succ_le_of_lt hn)
  have ht₀ : 0 < t := zero_lt_one.trans_le hN
  have hG := (Real.Gamma_pos_of_pos ht₀).ne'
  have hpow (x : ℝ) : t^x ≠ 0 := (Real.rpow_pos_of_pos ht₀ x).ne'
  have hG' : Real.Gamma (t+c) ≠ 0 := (Real.Gamma_pos_of_pos (by dsimp [c]; linarith)).ne'
  have hG₁ : Real.Gamma (t+1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hL : t+c/2 ≠ 0 := (show 0 < t+c/2 by dsimp [c]; linarith).ne'
  have hp : t^(a+1) * t^(b+1) = t^c * t := by
    rw [← Real.rpow_add ht₀, ← Real.rpow_add_one ht₀.ne']
    congr 1
    dsimp [c]
    ring
  change (2 : ℝ)^(a+b) * (t/(t+c/2) *
    (gammaScaledRatio (a+1) n * gammaScaledRatio (b+1) n /
      (gammaScaledRatio 1 n * gammaScaledRatio c n))) =
    t * classicalJacobiGammaSqNorm a b n
  unfold gammaScaledRatio classicalJacobiGammaSqNorm
  change (2 : ℝ)^(a+b) * (t/(t+c/2) *
    ((Real.Gamma (t+(a+1))/(Real.Gamma t*t^(a+1))) *
      (Real.Gamma (t+(b+1))/(Real.Gamma t*t^(b+1))) /
      ((Real.Gamma (t+1)/(Real.Gamma t*t^(1:ℝ))) *
        (Real.Gamma (t+c)/(Real.Gamma t*t^c))))) =
    t * ((2 : ℝ)^(a+b+1) * Real.Gamma (t+a+1) * Real.Gamma (t+b+1) /
      ((2*t+a+b+1) * Real.Gamma (t+1) * Real.Gamma (t+a+b+1)))
  rw [Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one,
    show t+(a+1)=t+a+1 by ring, show t+(b+1)=t+b+1 by ring,
    show t+a+b+1=t+c by dsimp [c]; ring,
    show 2*t+a+b+1=2*(t+c/2) by dsimp [c]; ring]
  have hratio' :
      ((Real.Gamma (t+a+1)/(Real.Gamma t*t^(a+1))) *
        (Real.Gamma (t+b+1)/(Real.Gamma t*t^(b+1))) /
        ((Real.Gamma (t+1)/(Real.Gamma t*t)) *
          (Real.Gamma (t+c)/(Real.Gamma t*t^c)))) =
        (Real.Gamma (t+a+1)*Real.Gamma (t+b+1)) /
          (Real.Gamma (t+1)*Real.Gamma (t+c)) := by
    rw [div_mul_div_comm, div_mul_div_comm, div_div_div_eq, mul_mul_mul_comm (Real.Gamma t) (t^(a+1)),
      mul_mul_mul_comm (Real.Gamma t) t, hp, mul_comm t (t^c)]
    field_simp [hG, ht₀.ne', hpow c, hG₁, hG']
  rw [hratio']
  field_simp [hL, hG₁, hG']

/-- The inverse square root of the Jacobi norm is bounded by a fixed
multiple of sqrt(n) on all positive ranks. -/
theorem exists_classicalJacobiGammaSqNorm_invSqrt_le (a b : ℝ) (ha : -1 < a) (hb : -1 < b) :
    ∃ C > 0, ∀ n : ℕ, 0 < n →
      (Real.sqrt (classicalJacobiGammaSqNorm a b n))⁻¹ ≤ C * Real.sqrt (n : ℝ) := by
  have hlim := (Real.continuous_sqrt.tendsto _).comp (tendsto_mul_classicalJacobiGammaSqNorm a b ha hb)
  have hpos : 0 < Real.sqrt ((2 : ℝ)^(a+b)) := Real.sqrt_pos.mpr (by positivity)
  have hi := hlim.inv₀ hpos.ne'
  obtain ⟨D, hD⟩ := hi.bddAbove_range
  refine ⟨max D 1, zero_lt_one.trans_le (le_max_right _ _), fun n hn => ?_⟩
  have ht : (0 : ℝ) < n := by exact_mod_cast hn
  have hN := classicalJacobiGammaSqNorm_pos a b ha hb n hn
  have hD' := hD (mem_range_self n)
  change (Real.sqrt ((n : ℝ) * classicalJacobiGammaSqNorm a b n))⁻¹ ≤ D at hD'
  rw [Real.sqrt_mul ht.le] at hD'
  have hn' := (Real.sqrt_pos.mpr ht).ne'
  have hs' := (Real.sqrt_pos.mpr hN).ne'
  calc
    _ = (Real.sqrt (n : ℝ) * Real.sqrt (classicalJacobiGammaSqNorm a b n))⁻¹ *
        Real.sqrt (n : ℝ) := by field_simp [hn', hs']
    _ ≤ _ := mul_le_mul_of_nonneg_right (hD'.trans (le_max_left _ _)) (Real.sqrt_nonneg _)

end ISDE
