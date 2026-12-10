import ISDE.Probability.ContinuousMartingaleDyadicPrefix
import ISDE.WeakSolution
import LaguerreEvolution.Internal.BrownianTaylorRemainderLimit




open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory Topology

namespace ISDE

open LaguerreGeneral.Internal (brownianDyadicGrid real_tendstoInMeasure_of_mean_square_tendsto)

/-- At the terminal horizon the predictable mesh process is the exact
`itoSum` used in the weak solution statement. -/
theorem martingaleDyadicIntegral_eq_itoSum {Ω : Type*}
    (X H : Time → Ω → ℝ) (t : Time) (n : ℕ) (w : Ω) :
    martingaleDyadicIntegral X H t n t w = itoSum (fun r => H r w) (fun r => X r w) t n := by
  have ht (j : ℕ) : martingaleDyadicTime t n j = t * (j : Time) / (2 : Time)^n := by
    rw [martingaleDyadicTime, brownianDyadicGrid, div_mul_eq_mul_div, mul_comm (j : Time) t]
  unfold martingaleDyadicIntegral
  rw [martingaleMeshIntegralProcess_eq_terminal X _ (monotone_martingaleDyadicTime t n) _ _ t
    (by rw [martingaleDyadicTime_end])]
  simp only [martingaleMeshIntegral, itoSum, ht]

/-- The exact sums of the SDE use only the integrand and driver on `[0,t]`. -/
theorem itoSum_eq_on_prefix (X Y B D : Time → ℝ) (t : Time) (n : ℕ)
    (hX : EqOn X Y (Icc 0 t)) (hB : EqOn B D (Icc 0 t)) :
    itoSum X B t n = itoSum Y D t n := by
  have h := martingaleDyadicIntegral_congr_prefix (fun r (_ : Unit) => B r)
    (fun r _ => D r) (fun r _ => X r) (fun r _ => Y r) t t n () hB hX
  simpa only [martingaleDyadicIntegral_eq_itoSum] using h

/-- Mean-square convergence of bounded stopped approximants yields the
convergence in probability of the literal sums in `SolvesSDE`. -/
theorem tendstoInMeasure_itoSum_of_martingaleDyadicIntegral_mean_square
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration Time mΩ) (X H : Time → Ω → ℝ) (hX₂ : ∀ t, MemLp (X t) 2 P)
    (hH : StronglyAdapted ℱ H) (C t : Time) (hHb : ∀ᵐ w ∂P, ∀ r, ‖H r w‖ ≤ (C : ℝ))
    (Y : Ω → ℝ) (hY : MemLp Y 2 P) (hlim : Tendsto (fun n => ∫ w,
      (martingaleDyadicIntegral X H t n t w - Y w)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n w => itoSum (fun r => H r w) (fun r => X r w) t n) atTop Y := by
  have h2 (n : ℕ) := (memLp_martingaleDyadicIntegral ℱ X H hX₂ hH C t hHb n t).sub hY
  have h := real_tendstoInMeasure_of_mean_square_tendsto (fun n => martingaleDyadicIntegral X H t n t) Y h2 hlim
  apply h.congr_left
  exact fun n => Eventually.of_forall fun w => martingaleDyadicIntegral_eq_itoSum X H t n w

end ISDE
