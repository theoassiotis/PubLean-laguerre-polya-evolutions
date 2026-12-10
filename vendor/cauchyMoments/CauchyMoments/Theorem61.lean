module
public import CauchyMoments.ScaledCauchyDensity
public import CauchyMoments.CauchyBesselProfileWronskian
public import CauchyMoments.GeneralizedCauchyDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Theorem6.1: actual scaled finite-N density converges to the corrected
literal Bessel density, uniformly on compact subsets of the positive half-line. -/

public section
noncomputable section
open Set Filter Topology
namespace CauchyMoments

private theorem locallyUniform_fixed (f : ℝ → ℝ) :
    TendstoLocallyUniformlyOn (fun _ : ℕ => f) f atTop (Ioi 0) := by
  apply TendstoUniformlyOn.tendstoLocallyUniformlyOn
  exact fun _ hu => Eventually.of_forall (fun _ _ _ => refl_mem_uniformity hu)

theorem continuousOn_cauchyBesselProfileWronskian (s : ℝ) (hs : 0<s) :
    ContinuousOn (cauchyBesselProfileWronskian s) (Ioi 0) := by
  have hA := continuousOn_jacobiBesselProfile s hs
  have hB := continuousOn_jacobiBesselProfile (s+1) (by linarith)
  have hDA := continuousOn_deriv_jacobiBesselProfile s hs
  have hDB := continuousOn_deriv_jacobiBesselProfile (s+1) (by linarith)
  exact (hA.mul hB).add (continuousOn_id.mul ((hB.mul hDA).sub (hA.mul hDB)))

theorem tendstoLocallyUniformlyOn_cauchyScaledWronskian (s : ℝ) (hs : 0<s) :
    TendstoLocallyUniformlyOn (fun N : ℕ => cauchyScaledWronskian s N hs)
      (cauchyBesselProfileWronskian s) atTop (Ioi 0) := by
  have hA := tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio s 1 hs (by norm_num)
  have hB := tendstoLocallyUniformlyOn_scaledPseudoJacobiRatio (s+1) 0 (by linarith) (by norm_num)
  have hDA := tendstoLocallyUniformlyOn_deriv_scaledPseudoJacobiRatio s 1 hs (by norm_num)
  have hDB := tendstoLocallyUniformlyOn_deriv_scaledPseudoJacobiRatio (s+1) 0 (by linarith) (by norm_num)
  have hcA := continuousOn_jacobiBesselProfile s hs
  have hcB := continuousOn_jacobiBesselProfile (s+1) (by linarith)
  have hcDA := continuousOn_deriv_jacobiBesselProfile s hs
  have hcDB := continuousOn_deriv_jacobiBesselProfile (s+1) (by linarith)
  exact (hA.mul₀ hB hcA hcB).add ((locallyUniform_fixed id).mul₀
    ((hB.mul₀ hDA hcB hcDA).sub (hA.mul₀ hDB hcA hcDB)) continuousOn_id
      ((hcB.mul hcDA).sub (hcA.mul hcDB)))

/-- The actual scaled density limit, first with the everywhere positive
size N+1. The normalization, growing weight and polynomial C1 limits are
proved internally. -/
theorem tendstoLocallyUniformlyOn_scaledCauchyDensity_succ (s : ℝ) (hs : 1/2<s) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun x : ℝ => ((N+1:ℕ):ℝ)*pseudoJacobiKernelDensity s (N+1) (by linarith) (((N+1:ℕ):ℝ)*x))
      (limitingCauchyBesselDensity s) atTop (Ioi 0) := by
  have hs0 : 0<s := by linarith
  have hC := (tendsto_cauchyDensityScaleConstant s hs0).tendstoUniformlyOn_const (s := Ioi (0:ℝ))
  have hP := locallyUniform_fixed (fun x : ℝ => x^(-2*s-2))
  have hPC : ContinuousOn (fun x : ℝ => x^(-2*s-2)) (Ioi 0) :=
    continuousOn_id.rpow_const (fun _ hx => Or.inl hx.ne')
  have hW := tendstoLocallyUniformlyOn_cauchyScalingWeight s hs0.le
  have hB := tendstoLocallyUniformlyOn_cauchyScaledWronskian s hs0
  have hcB := continuousOn_cauchyBesselProfileWronskian s hs0
  have h := ((hC.tendstoLocallyUniformlyOn.mul₀ hP continuousOn_const hPC).mul₀ hW
    (continuousOn_const.mul hPC) continuousOn_const).mul₀ hB
      ((continuousOn_const.mul hPC).mul continuousOn_const) hcB
  apply h.congr_right ?_ |>.congr ?_
  · intro x hx
    change cauchyDensityScaleLimit s*x^(-2*s-2)*1*cauchyBesselProfileWronskian s x=limitingCauchyBesselDensity s x
    rw [mul_one,limitingCauchyBesselDensity_eq_profileWronskian s x hs hx]
  · intro N x hx
    exact (scaledCauchyDensity_eq_factors s N hs0 x hx).symm

/-- Theorem6.1, with the actual size-N one-point density and the exact
source domain. The result is uniform on every compact subset of (0,infinity).
The limiting density uses the 1/pi prefactor. -/
theorem tendstoUniformlyOn_scaledCauchyDensity (s : ℝ) (hs : 1/2<s)
    (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => (N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x))
      (limitingCauchyBesselDensity s) atTop K := by
  have h := ((tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi).mp
    (tendstoLocallyUniformlyOn_scaledCauchyDensity_succ s hs)) K hKpos hK
  rw [Metric.tendstoUniformlyOn_iff] at h ⊢
  intro ε hε
  obtain ⟨n0,hn0⟩ := eventually_atTop.mp (h ε hε)
  apply eventually_atTop.mpr
  refine ⟨n0+1,?_⟩
  intro n hn x hx
  have ht := hn0 (n-1) (by omega) x hx
  simpa only [Nat.sub_add_cancel (show 1≤n by omega)] using ht

theorem tendstoLocallyUniformlyOn_scaledCauchyDensity (s : ℝ) (hs : 1/2<s) :
    TendstoLocallyUniformlyOn
      (fun N : ℕ => fun x : ℝ => (N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x))
      (limitingCauchyBesselDensity s) atTop (Ioi 0) := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_Ioi]
  intro K hKpos hK
  exact tendstoUniformlyOn_scaledCauchyDensity s hs K hK hKpos

theorem tendsto_scaledCauchyDensity (s x : ℝ) (hs : 1/2<s) (hx : 0<x) :
    Tendsto (fun N : ℕ => (N:ℝ)*pseudoJacobiKernelDensity s N (by linarith) ((N:ℝ)*x))
      atTop (𝓝 (limitingCauchyBesselDensity s x)) :=
  (tendstoLocallyUniformlyOn_scaledCauchyDensity s hs).tendsto_at hx

/-- Theorem6.1 for the actual full-range eigenvalue ensemble's counting
intensity, with exactly the source parameter and compact-set hypotheses. -/
theorem theorem6_1 (s : ℝ) (hs : 1/2<s) (K : Set ℝ) (hK : IsCompact K) (hKpos : K⊆Ioi 0) :
    TendstoUniformlyOn
      (fun N : ℕ => fun x : ℝ => (N:ℝ)*generalizedCauchyOnePointDensity s N (by linarith) ((N:ℝ)*x))
      (limitingCauchyBesselDensity s) atTop K := by
  have h := tendstoUniformlyOn_scaledCauchyDensity s hs K hK hKpos
  apply h.congr
  exact Eventually.of_forall (fun N x _ => by
    rw [generalizedCauchyOnePointDensity_eq_positive s N (by linarith)])

end CauchyMoments
end
