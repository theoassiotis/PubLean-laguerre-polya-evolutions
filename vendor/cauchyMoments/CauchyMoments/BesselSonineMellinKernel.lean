module
public import CauchyMoments.BesselSonineIntegral
public import CauchyMoments.BesselMellinScaling
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual absolute joint integrability for the Sonine-Mellin kernel.
This supplies the Fubini input for the square-Weber evaluation. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

@[expose] def besselSonineMellinKernel (a l : ℝ) (p : ℝ×ℝ) : ℝ :=
  p.2^(-l)*(1+p.1^2)^(-1:ℝ)*realBesselJ (2*a) (2*p.2*(1+p.1^2)^(-(1/2:ℝ)))

theorem sonineMellin_scale_power (l w : ℝ) (hw : 0<w) :
    w^(-1:ℝ)*(2*w^(-(1/2:ℝ)))^(l-1)=
      (2:ℝ)^(l-1)*w^(-(l+1)/2) := by
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (Real.rpow_nonneg hw.le _),←Real.rpow_mul hw.le]
  calc
    _ = (2:ℝ)^(l-1)*(w^(-1:ℝ)*w^(-(1/2:ℝ)*(l-1))) := by ring
    _ = _ := by
      rw [←Real.rpow_add hw]
      congr 1
      congr 1
      ring

theorem integrableOn_besselSonineMellin_fiber (a l t : ℝ) (ha : 0<a)
    (hl : 1/2<l) (hla : l<2*a+1) :
    IntegrableOn (fun x : ℝ => besselSonineMellinKernel a l (t,x)) (Ioi 0) := by
  have hi := (integrableOn_scaled_besselMellin (2*a) l (2*(1+t^2)^(-(1/2:ℝ)))
    (by linarith) hl hla (by positivity)).const_mul ((1+t^2)^(-1:ℝ))
  apply IntegrableOn.congr_fun hi _ measurableSet_Ioi
  intro x _
  unfold besselSonineMellinKernel
  dsimp only
  rw [show 2*(1+t^2)^(-(1/2:ℝ))*x=2*x*(1+t^2)^(-(1/2:ℝ)) by ring]
  ring

theorem integral_norm_besselSonineMellin_fiber (a l t : ℝ) :
    (∫ x : ℝ in Ioi 0,‖besselSonineMellinKernel a l (t,x)‖)=
      ((2:ℝ)^(l-1)*(∫ x : ℝ in Ioi 0,‖x^(-l)*realBesselJ (2*a) x‖))*
        (1+t^2)^(-((l+1)/2)) := by
  have hw : 0<1+t^2 := by positivity
  have he : (fun x : ℝ => ‖besselSonineMellinKernel a l (t,x)‖)=
      fun x : ℝ => (1+t^2)^(-1:ℝ)*‖x^(-l)*realBesselJ (2*a) ((2*(1+t^2)^(-(1/2:ℝ)))*x)‖ := by
    funext x
    unfold besselSonineMellinKernel
    rw [show 2*x*(1+t^2)^(-(1/2:ℝ))=2*(1+t^2)^(-(1/2:ℝ))*x by ring,
      show x^(-l)*(1+t^2)^(-1:ℝ)*realBesselJ (2*a) (2*(1+t^2)^(-(1/2:ℝ))*x)=
        (1+t^2)^(-1:ℝ)*(x^(-l)*realBesselJ (2*a) (2*(1+t^2)^(-(1/2:ℝ))*x)) by ring,
      norm_mul,Real.norm_eq_abs (r := (1+t^2)^(-1:ℝ)),abs_of_pos (Real.rpow_pos_of_pos hw _)]
  rw [he,integral_const_mul,integral_norm_scaled_besselMellin _ _ _ (by positivity)]
  rw [←mul_assoc,sonineMellin_scale_power l _ hw,show -(l+1)/2= -((l+1)/2) by ring]
  ring

/-- Absolute joint integrability is established from the actual scaled
single-J norm fiber and an actual convergent quadratic integral. -/
theorem integrable_besselSonineMellinKernel (a l : ℝ) (ha : 0<a)
    (hl : 1/2<l) (hla : l<2*a+1) :
    Integrable (besselSonineMellinKernel a l)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
  have hw : Continuous (fun p : ℝ×ℝ => (1+p.1^2)^(-1:ℝ)) :=
    (continuous_const.add (continuous_fst.pow 2)).rpow_const (fun p => Or.inl (by positivity : (1:ℝ)+p.1^2≠0))
  have hq : Continuous (fun p : ℝ×ℝ => 2*p.2*(1+p.1^2)^(-(1/2:ℝ))) :=
    (continuous_const.mul continuous_snd).mul
      ((continuous_const.add (continuous_fst.pow 2)).rpow_const (fun p => Or.inl (by positivity : (1:ℝ)+p.1^2≠0)))
  have hj := (continuousOn_realBesselJ (2*a)).comp (s := (Ioi (0:ℝ))×ˢ(Ioi (0:ℝ))) hq.continuousOn
    (fun p hp => show 0<2*p.2*(1+p.1^2)^(-(1/2:ℝ)) by have hp2 : 0<p.2 := hp.2; positivity)
  have hc : ContinuousOn (besselSonineMellinKernel a l) ((Ioi 0)×ˢ(Ioi 0)) :=
    ((continuous_snd.continuousOn.rpow_const (fun _ hp => Or.inl hp.2.ne')).mul hw.continuousOn).mul hj
  have hm : AEStronglyMeasurable (besselSonineMellinKernel a l)
      ((volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioi (0:ℝ)))) := by
    rw [Measure.prod_restrict]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  apply (integrable_prod_iff hm).mpr
  constructor
  · exact Filter.Eventually.of_forall (fun t => integrableOn_besselSonineMellin_fiber a l t ha hl hla)
  · apply ((integrableOn_quadraticPower ((l+1)/2) (by linarith)).const_mul
      ((2:ℝ)^(l-1)*(∫ x : ℝ in Ioi 0,‖x^(-l)*realBesselJ (2*a) x‖))).congr
    exact Filter.Eventually.of_forall (fun t => (integral_norm_besselSonineMellin_fiber a l t).symm)

end CauchyMoments
end
