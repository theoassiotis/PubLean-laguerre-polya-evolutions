module
public import CauchyMoments.BesselProductIntegrability
public import CauchyMoments.BesselLimitDensity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Full source-strip absolute convergence of the corrected Bessel density moment and reduction to three convergent products.
The Weber-Schafheitlin Gamma evaluations remain separate. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem besselDensityWronskian_eq_three_products (s t : ℝ) (ht : 0<t) :
    besselDensityWronskian s t=t⁻¹*realBesselJ (s+1/2) t*realBesselJ (s-1/2) t+
      (realBesselJ (s+1/2) t)^2-realBesselJ (s+3/2) t*realBesselJ (s-1/2) t := by
  unfold besselDensityWronskian
  rw [(hasDerivAt_realBesselJ (s+1/2) t ht).deriv,
    (hasDerivAt_realBesselJ (s-1/2) t ht).deriv,
    show s+1/2+1=s+3/2 by ring,show s-1/2+1=s+1/2 by ring]
  ring

theorem weighted_besselDensityWronskian_eq_three_products (s y t : ℝ) (ht : 0<t) :
    t^(1-y)*besselDensityWronskian s t=
      t^(-y)*realBesselJ (s+1/2) t*realBesselJ (s-1/2) t+
      t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t-
      t^(1-y)*realBesselJ (s+3/2) t*realBesselJ (s-1/2) t := by
  have hp : t^(1-y)*t⁻¹=t^(-y) := by
    rw [←Real.rpow_neg_one t,←Real.rpow_add ht]
    congr 1
    ring
  rw [besselDensityWronskian_eq_three_products s t ht]
  calc
    _ = (t^(1-y)*t⁻¹)*realBesselJ (s+1/2) t*realBesselJ (s-1/2) t+
        t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t-
        t^(1-y)*realBesselJ (s+3/2) t*realBesselJ (s-1/2) t := by ring
    _ = _ := by rw [hp]

theorem integrableOn_besselDensityWronskianMoment (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    IntegrableOn (fun t : ℝ => t^(1-y)*besselDensityWronskian s t) (Ioi 0) := by
  have h1 := integrableOn_besselProduct (s+1/2) (s-1/2) y (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h2 := integrableOn_besselProduct (s+1/2) (s+1/2) (y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h3 := integrableOn_besselProduct (s+3/2) (s-1/2) (y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show -(y-1)=1-y by ring] at h2 h3
  apply ((h1.add h2).sub h3).congr_fun _ measurableSet_Ioi
  intro t ht
  exact (weighted_besselDensityWronskian_eq_three_products s y t ht).symm

/-- Absolute convergence of the actual corrected source density moment
on the entire source domain of Proposition6.4. -/
theorem integrableOn_limitingCauchyBesselDensity_moment (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    IntegrableOn (fun x : ℝ => x^y*limitingCauchyBesselDensity s x) (Ioi 0) :=
  (integrableOn_limitingBesselMoment_inversion_iff s y hs).mpr
    (integrableOn_besselDensityWronskianMoment s y hs hy hys)

/-- The actual convergent source moment is reduced to three actual
convergent positive-order Bessel product integrals, without assuming their
Gamma evaluations. -/
theorem integral_limitingBesselMoment_eq_three_products (s y : ℝ)
    (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    (∫ x : ℝ in Ioi 0,x^y*limitingCauchyBesselDensity s x)=
      (1/2:ℝ)*((∫ t : ℝ in Ioi 0,t^(-y)*realBesselJ (s+1/2) t*realBesselJ (s-1/2) t)+
        (∫ t : ℝ in Ioi 0,t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t)-
        (∫ t : ℝ in Ioi 0,t^(1-y)*realBesselJ (s+3/2) t*realBesselJ (s-1/2) t)) := by
  have h1 := integrableOn_besselProduct (s+1/2) (s-1/2) y (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h2 := integrableOn_besselProduct (s+1/2) (s+1/2) (y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  have h3 := integrableOn_besselProduct (s+3/2) (s-1/2) (y-1) (by linarith) (by linarith)
    (by linarith) (by linarith)
  rw [show -(y-1)=1-y by ring] at h2 h3
  rw [integral_limitingBesselMoment_inversion s y hs]
  congr 1
  calc
    _ = ∫ t : ℝ in Ioi 0,
        (t^(-y)*realBesselJ (s+1/2) t*realBesselJ (s-1/2) t+
          t^(1-y)*realBesselJ (s+1/2) t*realBesselJ (s+1/2) t-
          t^(1-y)*realBesselJ (s+3/2) t*realBesselJ (s-1/2) t) :=
      setIntegral_congr_fun measurableSet_Ioi (fun t ht => weighted_besselDensityWronskian_eq_three_products s y t ht)
    _ = _ := (integral_sub (h1.add h2) h3).trans
      (congrArg (fun z : ℝ => z-(∫ t : ℝ in Ioi 0,
        t^(1-y)*realBesselJ (s+3/2) t*realBesselJ (s-1/2) t)) (integral_add h1 h2))

end CauchyMoments
end
