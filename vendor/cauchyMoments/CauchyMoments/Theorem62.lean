module
public import CauchyMoments.HermitianRealMomentBridge
public import CauchyMoments.Proposition63
public import CauchyMoments.Proposition64
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Theorem6.2: the actual matrix Q moment has the printed explicit large-N limit,
including k=0 and the full source range0≤k<s-1/2. -/
public section
noncomputable section
open MeasureTheory Set Filter Topology
namespace CauchyMoments

theorem tendsto_hermitianAbsoluteMoment_zero_div_sq (s : ℝ) (hs : 0<s) :
    Tendsto (fun N : ℕ => hermitianAbsoluteMoment s 0 N hs/(N:ℝ)^2) atTop (𝓝 0) := by
  apply (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  rw [hermitianAbsoluteMoment_zero]
  have hn : (N:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  field_simp

theorem tendsto_hermitianLowerMoment (s k : ℝ) (hs : 1/2<s)
    (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ => hermitianAbsoluteMoment s (2*k) N (by linarith)/(N:ℝ)^(2*k+2))
      atTop (𝓝 0) := by
  rcases hk.eq_or_lt with rfl|hk
  · simpa only [mul_zero,zero_add,Real.rpow_two] using
      tendsto_hermitianAbsoluteMoment_zero_div_sq s (by linarith)
  · exact proposition6_3_47 s (2*k) hs (by linarith) (by linarith)

/-- The dominant absolute moment has twice the positive-half-line Gamma value. -/
theorem tendsto_hermitianUpperMoment (s k : ℝ) (hs : 1/2<s)
    (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ => hermitianAbsoluteMoment s (2*k+2) N (by linarith)/(N:ℝ)^(2*k+2))
      atTop (𝓝 (s*Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)/
        (2*Real.sqrt Real.pi*Real.Gamma (k+2)*Real.Gamma (s+k+3/2)))) := by
  have ht := (proposition6_3_46 s (2*k+2) hs (by linarith) (by linarith)).const_mul 2
  rw [integral_limitingBesselMoment_eq_gamma s (2*k+2) hs (by linarith) (by linarith),
    show (2*k+2-1)/2=k+1/2 by ring,show s+(1-(2*k+2))/2=s-k-1/2 by ring,
    show (2*k+2)/2+1=k+2 by ring,show s+(1+(2*k+2))/2=s+k+3/2 by ring] at ht
  convert ht using 1
  · funext N
    unfold hermitianAbsoluteMoment
    ring_nf
  · ring_nf

/-- Theorem6.2 for the real part of the existing actual matrix Q moment.
No moment limit, integral evaluation or spectral identity is a hypothesis. -/
theorem theorem6_2 (s k : ℝ) (hs : 1/2<s) (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ =>
      (hermitianCauchyMoment s N (by linarith) (k:ℂ)
        (by simpa using (show -1/2<k by linarith)) (by simpa using hks)).re/(N:ℝ)^(2*k+2))
      atTop (𝓝 (s*Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)/
        (2*Real.sqrt Real.pi*Real.Gamma (k+2)*Real.Gamma (s+k+3/2)))) := by
  have ht := (tendsto_hermitianUpperMoment s k hs hk hks).add
    (tendsto_hermitianLowerMoment s k hs hk hks)
  rw [add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro N
  dsimp only [Function.comp_apply]
  rw [hermitianCauchyMoment_ofReal_eq_absoluteMoments s k N hs hk hks,Complex.ofReal_re,add_div]

/-- The same source limit with the actual real functional-calculus trace
integral displayed, under the determinant-density Hermitian probability law. -/
theorem theorem6_2_integral (s k : ℝ) (hs : 1/2<s) (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ =>
      (∫H : HermitianMatrix N,hermitianAbsolutePowerTrace (2*k+2) H+
        hermitianAbsolutePowerTrace (2*k) H ∂hermitianCauchyMeasure s N (by linarith))/(N:ℝ)^(2*k+2))
      atTop (𝓝 (s*Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)/
        (2*Real.sqrt Real.pi*Real.Gamma (k+2)*Real.Gamma (s+k+3/2)))) := by
  apply (theorem6_2 s k hs hk hks).congr'
  apply Eventually.of_forall
  intro N
  dsimp only [Function.comp_apply]
  rw [hermitianCauchyMoment_ofReal_eq_absoluteMoments s k N hs hk hks,Complex.ofReal_re,
    integral_add
      (integrable_hermitianAbsolutePowerTrace_nonneg s (2*k+2) N hs (by linarith) (by linarith))
      (integrable_hermitianAbsolutePowerTrace_nonneg s (2*k) N hs (by linarith) (by linarith))]
  rfl

/-- The actual complex-valued Q carrier converges to the same real Gamma value. -/
theorem theorem6_2_complex (s k : ℝ) (hs : 1/2<s) (hk : 0≤k) (hks : k<s-1/2) :
    Tendsto (fun N : ℕ =>
      hermitianCauchyMoment s N (by linarith) (k:ℂ)
        (by simpa using (show -1/2<k by linarith)) (by simpa using hks)/(((N:ℝ)^(2*k+2):ℝ):ℂ))
      atTop (𝓝 ((s*Real.Gamma (k+1/2)*Real.Gamma (s-k-1/2)/
        (2*Real.sqrt Real.pi*Real.Gamma (k+2)*Real.Gamma (s+k+3/2)):ℝ):ℂ)) := by
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (theorem6_2 s k hs hk hks)).congr'
  apply Eventually.of_forall
  intro N
  dsimp only [Function.comp_apply]
  rw [hermitianCauchyMoment_ofReal_eq_absoluteMoments s k N hs hk hks,Complex.ofReal_re,Complex.ofReal_div]

end CauchyMoments
end
