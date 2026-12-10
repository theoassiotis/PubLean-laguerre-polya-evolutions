module

public import GLNSpde.Finite.MatrixGLSpectralChartLogEdge

/-! Exact deterministic time-integral bridge for the paper's quarter-time,
reversed-index and exponential edge normalization. This does not assert the
remaining stochastic time-change or global exit-exhaustion comparison. -/

@[expose] public section

open Set MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace GLNSpde
open Draft

/-- Quarter-time substitution for the receiving time integral, including zero. -/
theorem spectralChart_timeIntegral_quarter (f : Time → ℝ) (T : Time) :
    timeIntegral f (T/4) = (1/4:ℝ)*timeIntegral (fun t => f (t/4)) T := by
  unfold timeIntegral
  have harg (x : ℝ) : (x/4).toNNReal = x.toNNReal/4 := by
    rw [← one_div_mul_eq_div, Real.toNNReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_div, NNReal.coe_ofNat, Real.coe_toNNReal']
    rw [max_eq_left (by norm_num : (0:ℝ) ≤ 1/4)]
    ring
  simpa only [NNReal.coe_div, NNReal.coe_ofNat, mul_zero, smul_eq_mul,
    one_div_mul_eq_div, harg] using
    (intervalIntegral.smul_integral_comp_mul_left (fun x : ℝ => f x.toNNReal)
      (a := 0) (b := (T:ℝ)) (1/4:ℝ)).symm

/-- Integral-level cancellation of the unscaled rank drift. -/
theorem spectralChart_log_edge_integral (n : ℕ) (f : Time → ℝ) (T : Time)
    (hf : IntervalIntegrable (fun r : ℝ => f r.toNNReal) volume 0 ((T/4:Time):ℝ)) :
    timeIntegral (fun t => 4*f t+2*(n:ℝ)) (T/4) - (n:ℝ)*(T:ℝ)/2 =
      timeIntegral (fun t => f (t/4)) T := by
  have hsplit : timeIntegral (fun t => 4*f t+2*(n:ℝ)) (T/4) =
      4*timeIntegral f (T/4)+2*(n:ℝ)*((T/4:Time):ℝ) := by
    unfold timeIntegral
    rw [intervalIntegral.integral_add (hf.const_mul 4) intervalIntegrable_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    ring
  rw [hsplit,spectralChart_timeIntegral_quarter]
  simp only [NNReal.coe_div,NNReal.coe_ofNat]
  ring

/-- Logarithm of the source edge-normalized row, reversed to increasing order. -/
noncomputable def spectralChartLogEdgePath {n : ℕ} (x : Time → Fin n → ℝ)
    (t : Time) (i : Fin n) : ℝ := x (t/4) i.rev-(n:ℝ)*(t:ℝ)/2

/-- The actual unscaled additive log equation transports exactly to the
source edge equation. Only the deterministic integral transformation is
performed here; Brownian time transport and global comparison remain separate. -/
theorem spectralChart_log_edge_equation {n : ℕ} (θ : ℝ)
    (x noise : Time → Fin n → ℝ) (T : Time) (i : Fin n)
    (hint : IntervalIntegrable
      (fun r : ℝ => glLogParticleDrift θ (x r.toNNReal) i.rev) volume 0 ((T/4:Time):ℝ))
    (hx : x (T/4) i.rev-x 0 i.rev = 2*noise (T/4) i.rev+
      timeIntegral (fun t => 4*glLogParticleDrift θ (x t) i.rev+2*(n:ℝ)) (T/4)) :
    spectralChartLogEdgePath x T i-spectralChartLogEdgePath x 0 i =
      2*noise (T/4) i.rev+
        timeIntegral (fun t => glLogParticleDrift θ (spectralChartLogEdgePath x t) i) T := by
  have heq : (fun t => glLogParticleDrift θ (spectralChartLogEdgePath x t) i) =
      (fun t => glLogParticleDrift θ (x (t/4)) i.rev) := by
    funext t
    unfold spectralChartLogEdgePath
    rw [spectralChart_glLogParticleDrift_sub_const]
    exact spectralChart_glLogParticleDrift_comp_equiv θ (x (t/4)) Fin.revPerm i
  rw [heq]
  have hi := spectralChart_log_edge_integral n (fun t => glLogParticleDrift θ (x t) i.rev) T hint
  simp only [spectralChartLogEdgePath,zero_div,NNReal.coe_zero,mul_zero,zero_div,sub_zero]
  linarith

end GLNSpde
