module
public import CauchyMoments.BesselGaussianIntegral
public import CauchyMoments.BesselMellinIntegrability
public import CauchyMoments.InverseGammaIntegral
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! Absolute integrability and fiber integrals for the actual Gaussian-Bessel Mellin kernel. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

@[expose] def besselMellinGaussianKernel (a l : ℝ) (p : ℝ×ℝ) : ℝ :=
  p.2^((a+l+1)/2-1)*p.1^(a+1)*Real.exp (-p.2*p.1^2)*realBesselJ a p.1

theorem besselMellinGaussian_power (a l x : ℝ) (hx : 0<x) :
    x^(a+1)*(x^2)^(-((a+l+1)/2))=x^(-l) := by
  rw [←Real.rpow_two,←Real.rpow_mul hx.le,←Real.rpow_add hx]
  congr 1
  ring

theorem integral_besselMellinGaussian_kernel_right (a l x : ℝ)
    (hu : 0<(a+l+1)/2) (hx : 0<x) :
    (∫ b : ℝ in Ioi 0,besselMellinGaussianKernel a l (x,b))=
      Real.Gamma ((a+l+1)/2)*x^(-l)*realBesselJ a x := by
  have he : (fun b : ℝ => besselMellinGaussianKernel a l (x,b))=
      fun b : ℝ => (x^(a+1)*realBesselJ a x)*(b^((a+l+1)/2-1)*Real.exp (-(x^2)*b)) := by
    funext b
    unfold besselMellinGaussianKernel
    rw [show -b*x^2=-(x^2)*b by ring]
    ring
  rw [he,integral_const_mul,integral_laplaceGamma _ _ hu (sq_pos_of_pos hx)]
  calc
    _ = Real.Gamma ((a+l+1)/2)*(x^(a+1)*(x^2)^(-((a+l+1)/2)))*realBesselJ a x := by ring
    _ = _ := by rw [besselMellinGaussian_power a l x hx]

theorem integral_norm_besselMellinGaussian_kernel_right (a l x : ℝ)
    (hu : 0<(a+l+1)/2) (hx : 0<x) :
    (∫ b : ℝ in Ioi 0,‖besselMellinGaussianKernel a l (x,b)‖)=
      Real.Gamma ((a+l+1)/2)*x^(-l)*|realBesselJ a x| := by
  have he : ∀ᵐ b : ℝ ∂volume.restrict (Ioi 0),‖besselMellinGaussianKernel a l (x,b)‖=
      (x^(a+1)*|realBesselJ a x|)*(b^((a+l+1)/2-1)*Real.exp (-(x^2)*b)) := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with b hb
    unfold besselMellinGaussianKernel
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hb _),abs_of_pos (Real.rpow_pos_of_pos hx _),
      abs_of_pos (Real.exp_pos _),show -b*x^2=-(x^2)*b by ring]
    ring
  rw [integral_congr_ae he,integral_const_mul,integral_laplaceGamma _ _ hu (sq_pos_of_pos hx)]
  calc
    _ = Real.Gamma ((a+l+1)/2)*(x^(a+1)*(x^2)^(-((a+l+1)/2)))*|realBesselJ a x| := by ring
    _ = _ := by rw [besselMellinGaussian_power a l x hx]

theorem integrable_besselMellinGaussianKernel (a l : ℝ)
    (ha : 0<a) (hl : 1/2<l) (hla : l<a+1) :
    Integrable (besselMellinGaussianKernel a l)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hu : 0<(a+l+1)/2 := by linarith
  have hj : ContinuousOn (fun p : ℝ×ℝ => realBesselJ a p.1) ((Ioi 0)×ˢ(Ioi 0)) :=
    (continuousOn_realBesselJ a).comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hc : ContinuousOn (besselMellinGaussianKernel a l) ((Ioi 0)×ˢ(Ioi 0)) :=
    (((continuous_snd.continuousOn.rpow_const (fun _ hp => Or.inl hp.2.ne')).mul
      (continuous_fst.continuousOn.rpow_const (fun _ hp => Or.inl hp.1.ne'))).mul
        (show Continuous (fun p : ℝ×ℝ => Real.exp (-p.2*p.1^2)) by fun_prop).continuousOn).mul hj
  have hm : AEStronglyMeasurable (besselMellinGaussianKernel a l)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    have hi := (integrableOn_laplaceGamma ((a+l+1)/2) (x^2) hu (sq_pos_of_pos hx)).const_mul
      (x^(a+1)*realBesselJ a x)
    apply hi.congr
    filter_upwards [] with b
    unfold besselMellinGaussianKernel
    rw [show -b*x^2=-(x^2)*b by ring]
    ring
  · apply ((integrableOn_besselMellin a l ha hl hla).norm.const_mul (Real.Gamma ((a+l+1)/2))).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
    rw [integral_norm_besselMellinGaussian_kernel_right a l x hu hx,
      Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hx _)]
    ring

end CauchyMoments
end
