import ISDE.Probability.ContinuousMartingaleIntegrator

/-! Prefix agreement and stopping of dyadic predictable sums. -/

open Set
open scoped NNReal

namespace ISDE

open LaguerreGeneral.Internal (brownianIntervalIntegral)

/-- A dyadic predictable sum at `t` uses the driver and integrand only up to `t`. -/
theorem martingaleDyadicIntegral_congr_prefix {Ω : Type*}
    (X Y H J : ℝ≥0 → Ω → ℝ) (T t : ℝ≥0) (n : ℕ) (w : Ω)
    (hX : EqOn (fun r => X r w) (fun r => Y r w) (Icc 0 t))
    (hH : EqOn (fun r => H r w) (fun r => J r w) (Icc 0 t)) :
    martingaleDyadicIntegral X H T n t w = martingaleDyadicIntegral Y J T n t w := by
  unfold martingaleDyadicIntegral martingaleMeshIntegralProcess
  apply Finset.sum_congr rfl
  intro j _
  let a := martingaleDyadicTime T n j
  let b := martingaleDyadicTime T n (j + 1)
  have hab : a ≤ b := monotone_martingaleDyadicTime T n (Nat.le_succ j)
  change H a w * (X (min t b) w - X (min t a) w) =
    J a w * (Y (min t b) w - Y (min t a) w)
  by_cases hat : a ≤ t
  · have h₁ : X (min t b) w = Y (min t b) w := hX ⟨bot_le, min_le_left _ _⟩
    have h₂ : X (min t a) w = Y (min t a) w := hX ⟨bot_le, min_le_left _ _⟩
    have h₃ : H a w = J a w := hH ⟨bot_le, hat⟩
    rw [h₁, h₂, h₃]
  · have hta : t ≤ a := (lt_of_not_ge hat).le
    simp only [min_eq_left hta, min_eq_left (hta.trans hab), sub_self, mul_zero]

/-- A left-end sum against a stopped driver is itself stopped. -/
theorem martingaleDyadicIntegral_eq_of_stopped_driver {Ω : Type*}
    (X H : ℝ≥0 → Ω → ℝ) (T ρ t : ℝ≥0) (n : ℕ) (w : Ω)
    (hX : ∀ r, X (min r ρ) w = X r w) :
    martingaleDyadicIntegral X H T n (min t ρ) w = martingaleDyadicIntegral X H T n t w := by
  unfold martingaleDyadicIntegral martingaleMeshIntegralProcess
  apply Finset.sum_congr rfl
  intro j _
  have hm (s : ℝ≥0) : min (min t ρ) s = min (min t s) ρ := min_right_comm _ _ _
  simp only [martingaleIntervalIntegral, brownianIntervalIntegral, hm, hX]

end ISDE
