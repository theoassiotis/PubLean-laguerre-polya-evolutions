import ISDE.PathConvergence
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.UniformSpace.UniformConvergence

/-! A fixed geometric sequence turns the stopped approximation error bound
for smoothed mass into one almost sure compact-time convergence event. -/

open Filter MeasureTheory Set
open scoped BigOperators NNReal ENNReal Topology

namespace ISDE

/-- One common deterministic sequence for all particles, times and horizons. -/
noncomputable def smoothedMassScale (n : ℕ) : ℝ := (1 / 16 : ℝ) ^ (n + 1)

private noncomputable def smoothedMassErrorThreshold (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private def smoothedMassTraceCap (b : ℝ) (n : ℕ) : ℝ := (b + 1) * (2 : ℝ) ^ (n + 1)

theorem smoothedMassScale_pos (n : ℕ) : 0 < smoothedMassScale n := by
  unfold smoothedMassScale
  positivity

theorem tendsto_smoothedMassScale : Tendsto smoothedMassScale atTop (𝓝 (0 : ℝ)) := by
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/16)
    (by norm_num : (1/16 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)

private theorem smoothedMassErrorThreshold_pos (n : ℕ) : 0 < smoothedMassErrorThreshold n := by
  unfold smoothedMassErrorThreshold
  positivity

private theorem tendsto_smoothedMassErrorThreshold :
    Tendsto smoothedMassErrorThreshold atTop (𝓝 (0 : ℝ)) :=
  (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1)

private theorem smoothedMassTraceCap_gt {b : ℝ} (hb : 0 ≤ b) (n : ℕ) :
    b < smoothedMassTraceCap b n := by
  have hpow : 1 ≤ (2 : ℝ) ^ (n+1) := one_le_pow₀ (by norm_num)
  have hbp : 0 ≤ b+1 := by linarith
  have h := mul_le_mul_of_nonneg_left hpow hbp
  dsimp [smoothedMassTraceCap]
  linarith

private theorem smoothedMassErrorBound_eq (b C T : ℝ) (hb : 0 ≤ b) (n : ℕ) :
    8 * smoothedMassScale n * smoothedMassTraceCap b n * T /
        smoothedMassErrorThreshold n ^ 2 + C / smoothedMassTraceCap b n =
      (8 * (b+1) * T + C / (b+1)) * smoothedMassErrorThreshold n := by
  let q := smoothedMassErrorThreshold n
  have hq : q ≠ 0 := (smoothedMassErrorThreshold_pos n).ne'
  have hb' : b+1 ≠ 0 := by linarith
  have he : smoothedMassScale n = q ^ 4 := by
    change (1/16 : ℝ) ^ (n+1) = ((1/2 : ℝ) ^ (n+1)) ^ 4
    calc
      _ = ((1/2 : ℝ)^4)^(n+1) := by norm_num
      _ = _ := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hr : smoothedMassTraceCap b n = (b+1) / q := by
    apply (eq_div_iff hq).mpr
    change ((b+1) * 2^(n+1)) * (1/2 : ℝ)^(n+1) = b+1
    rw [mul_assoc, ← mul_pow]
    norm_num
  rw [he, hr]
  change 8 * q^4 * ((b+1)/q) * T / q^2 + C / ((b+1)/q) =
    (8*(b+1)*T+C/(b+1))*q
  field_simp

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- The maximal error estimate yields one event on which the same
geometric regularization converges uniformly on every compact time interval.
The estimate is stated with outer probabilities and needs no measurability
assumption on the error family. -/
theorem ae_tendstoUniformlyOn_smoothedMassError
    {b : ℝ} (hb : 0 ≤ b) (C : Time → ℝ) (M : ℝ → Time → Ω → ℝ)
    (hBound : ∀ (ε : ℝ), 0 < ε → ∀ (T : Time) (δ : ℝ), 0 < δ →
      ∀ R : ℝ, b < R →
      μ.real {ω | ∃ t ≤ T, δ < ‖M ε t ω‖} ≤
        8 * ε * R * (T : ℝ) / δ ^ 2 + C T / R) :
    ∀ᵐ ω ∂μ, ∀ T : Time, TendstoUniformlyOn
      (fun n t => M (smoothedMassScale n) t ω) (fun _ => 0) atTop (Icc 0 T) := by
  let E (k n : ℕ) : Set Ω :=
    {ω | ∃ t ≤ (k : Time), smoothedMassErrorThreshold n < ‖M (smoothedMassScale n) t ω‖}
  have hSummable (k : ℕ) : (∑' n, μ (E k n)) ≠ ∞ := by
    let A := 8 * (b+1) * (k : ℝ) + C (k : Time) / (b+1)
    have hR (n : ℕ) : μ.real (E k n) ≤ A * smoothedMassErrorThreshold n := by
      exact (hBound _ (smoothedMassScale_pos n) _ _ (smoothedMassErrorThreshold_pos n)
        _ (smoothedMassTraceCap_gt hb n)).trans_eq (smoothedMassErrorBound_eq b _ _ hb n)
    have hs : Summable (fun n => A * smoothedMassErrorThreshold n) := by
      have hgeom := summable_geometric_of_abs_lt_one (by norm_num : |(1/2 : ℝ)| < 1)
      exact ((summable_nat_add_iff 1).mpr hgeom).mul_left A
    apply ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    apply ENNReal.tsum_le_tsum
    intro n
    rw [← ofReal_measureReal (μ := μ) (s := E k n)]
    exact ENNReal.ofReal_le_ofReal (hR n)
  have hAE : ∀ᵐ ω ∂μ, ∀ k : ℕ, ∀ᶠ n in atTop, ω ∉ E k n :=
    ae_all_iff.mpr fun k => ae_eventually_notMem (hSummable k)
  filter_upwards [hAE] with ω hω T
  obtain ⟨k, hk⟩ := exists_nat_ge (T : ℝ)
  have hTk : T ≤ (k : Time) := by exact_mod_cast hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro δ hδ
  filter_upwards [hω k,
    tendsto_smoothedMassErrorThreshold.eventually (gt_mem_nhds hδ)] with n hn hδn t ht
  have hnorm : ‖M (smoothedMassScale n) t ω‖ ≤ smoothedMassErrorThreshold n := by
    apply le_of_not_gt
    intro h
    exact hn ⟨t, ht.2.trans hTk, h⟩
  simpa only [dist_zero_left, Real.norm_eq_abs, abs_norm] using hnorm.trans_lt hδn

/-- In particular, the compact-time conclusion holds on one event for
every individual time. -/
theorem ae_tendsto_smoothedMassError
    {b : ℝ} (hb : 0 ≤ b) (C : Time → ℝ) (M : ℝ → Time → Ω → ℝ)
    (hBound : ∀ (ε : ℝ), 0 < ε → ∀ (T : Time) (δ : ℝ), 0 < δ →
      ∀ R : ℝ, b < R →
      μ.real {ω | ∃ t ≤ T, δ < ‖M ε t ω‖} ≤
        8 * ε * R * (T : ℝ) / δ ^ 2 + C T / R) :
    ∀ᵐ ω ∂μ, ∀ t : Time, Tendsto (fun n => M (smoothedMassScale n) t ω) atTop (𝓝 0) := by
  filter_upwards [ae_tendstoUniformlyOn_smoothedMassError μ hb C M hBound] with ω hω t
  exact (hω t).tendsto_at ⟨bot_le, le_rfl⟩

end ISDE
