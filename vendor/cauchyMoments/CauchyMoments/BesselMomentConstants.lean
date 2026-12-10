module
public import CauchyMoments.QuadraticBeta
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! Exact source Bessel constants and the checked Section6 factor-of-two discrepancy.
The user authorized correcting Theorem6.1 to 1/pi and retaining equation48. -/

public section
noncomputable section
open Real
namespace CauchyMoments

@[expose] def limitingBesselMomentValue (s y : ℝ) : ℝ :=
  s*Real.Gamma ((y-1)/2)*Real.Gamma (s+(1-y)/2)/
    (4*Real.sqrt Real.pi*Real.Gamma (y/2+1)*Real.Gamma (s+(1+y)/2))

@[expose] def printedBesselDensityCoefficient (s : ℝ) : ℝ :=
  Real.Gamma (s+1)^2*Real.Gamma (s+1/2)*Real.Gamma (s+3/2)*(2:ℝ)^(4*s)/
    (2*Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))

theorem printed_proposition64_gamma_combination_at_one_two :
    (1/2:ℝ)^(2+2)*Gamma (2-1)*
      (Gamma (1-(1/2)*2+3/2)/(Gamma ((1/2)*2)^2*Gamma ((2+1)/2+1))+
       Gamma (1-(1/2)*2+1/2)/(Gamma ((1/2)*2)^2*Gamma ((2-1)/2+1))-
       Gamma (1-(1/2)*2+3/2)/(Gamma ((1/2)*2-1)*Gamma ((2+1)/2+1)*Gamma ((1/2)*2+1))-
       Gamma (1-(1/2)*2+1/2)/(Gamma ((1/2)*2-1)*Gamma ((2-1)/2+1)*Gamma ((1/2)*2+1)))=1/6 := by
  norm_num [Gamma_zero,Gamma_one]
  have h1 : Gamma (3/2:ℝ)=(1/2)*Gamma (1/2:ℝ) := by
    have h := Gamma_add_one (by norm_num : (1/2:ℝ)≠0)
    norm_num at h
    exact h
  have h2 : Gamma (5/2:ℝ)=(3/2)*Gamma (3/2:ℝ) := by
    have h := Gamma_add_one (by norm_num : (3/2:ℝ)≠0)
    norm_num at h
    exact h
  rw [h2,h1]
  have hn : Gamma (1/2:ℝ)≠0 := (Gamma_pos_of_pos (by norm_num)).ne'
  field_simp
  ring

theorem printed_proposition64_rhs_at_one_two :
    (1:ℝ)*Gamma ((2-1)/2)*Gamma (1+(1-2)/2)/
      (4*sqrt Real.pi*Gamma (2/2+1)*Gamma (1+(1+2)/2))=1/3 := by
  norm_num [Gamma_nat_eq_factorial]
  have h1 : Gamma (3/2:ℝ)=(1/2)*Gamma (1/2:ℝ) := by
    have h := Gamma_add_one (by norm_num : (1/2:ℝ)≠0)
    norm_num at h
    exact h
  have h2 : Gamma (5/2:ℝ)=(3/2)*Gamma (3/2:ℝ) := by
    have h := Gamma_add_one (by norm_num : (3/2:ℝ)≠0)
    norm_num at h
    exact h
  rw [h2,h1,Gamma_one_half_eq]
  have hp : sqrt Real.pi≠0 := (sqrt_pos.mpr pi_pos).ne'
  field_simp
  ring

theorem printedBesselDensityCoefficient_eq_quarter (s : ℝ) (hs : 1/2<s) :
    printedBesselDensityCoefficient s=1/4 := by
  have h1 := Real.Gamma_mul_Gamma_add_half (s+1/2)
  have h2 := Real.Gamma_mul_Gamma_add_half (s+1)
  have hp : Real.sqrt Real.pi*Real.sqrt Real.pi=Real.pi := Real.mul_self_sqrt Real.pi_pos.le
  have he : Real.Gamma (s+1)^2*Real.Gamma (s+1/2)*Real.Gamma (s+3/2)=
      Real.Gamma (2*s+1)*Real.Gamma (2*s+2)*(2:ℝ)^(-4*s-1)*Real.pi := by
    calc
      _ = (Real.Gamma (s+1/2)*Real.Gamma ((s+1/2)+1/2))*
          (Real.Gamma (s+1)*Real.Gamma ((s+1)+1/2)) := by
        rw [show s+1/2+1/2=s+1 by ring,show s+1+1/2=s+3/2 by ring]
        ring
      _ = _ := by
        rw [h1,h2]
        rw [show 2*(s+1/2)=2*s+1 by ring,show 2*(s+1)=2*s+2 by ring]
        rw [show (Real.Gamma (2*s+1)*(2:ℝ)^(1-(2*s+1))*Real.sqrt Real.pi)*
            (Real.Gamma (2*s+2)*(2:ℝ)^(1-(2*s+2))*Real.sqrt Real.pi)=
          Real.Gamma (2*s+1)*Real.Gamma (2*s+2)*
            ((2:ℝ)^(1-(2*s+1))*(2:ℝ)^(1-(2*s+2)))*
              (Real.sqrt Real.pi*Real.sqrt Real.pi) by ring]
        rw [←Real.rpow_add (by norm_num : (0:ℝ)<2),hp]
        congr 2
        congr 1
        ring
  have hpow : (2:ℝ)^(-4*s-1)*(2:ℝ)^(4*s)=1/2 := by
    rw [←Real.rpow_add (by norm_num : (0:ℝ)<2)]
    rw [show -4*s-1+4*s=(-1:ℝ) by ring]
    norm_num
  unfold printedBesselDensityCoefficient
  rw [he]
  rw [show Real.Gamma (2*s+1)*Real.Gamma (2*s+2)*(2:ℝ)^(-4*s-1)*Real.pi*(2:ℝ)^(4*s)=
      Real.Gamma (2*s+1)*Real.Gamma (2*s+2)*Real.pi*((2:ℝ)^(-4*s-1)*(2:ℝ)^(4*s)) by ring,hpow]
  have hg1 := (Real.Gamma_pos_of_pos (by linarith : 0<2*s+1)).ne'
  have hg2 := (Real.Gamma_pos_of_pos (by linarith : 0<2*s+2)).ne'
  field_simp
  ring

theorem limitingBesselMomentValue_pos (s y : ℝ) (hs : 1/2<s) (hy : 1<y) (hys : y<2*s+1) :
    0<limitingBesselMomentValue s y := by
  unfold limitingBesselMomentValue
  apply div_pos
  · exact mul_pos (mul_pos (by linarith) (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))
  · exact mul_pos (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith))



@[expose] def correctedBesselDensityCoefficient (s : ℝ) : ℝ :=
  Real.Gamma (s+1)^2*Real.Gamma (s+1/2)*Real.Gamma (s+3/2)*(2:ℝ)^(4*s)/
    (Real.pi*Real.Gamma (2*s+1)*Real.Gamma (2*s+2))

theorem correctedBesselDensityCoefficient_eq_half (s : ℝ) (hs : 1/2<s) :
    correctedBesselDensityCoefficient s=1/2 := by
  have he : correctedBesselDensityCoefficient s=2*printedBesselDensityCoefficient s := by
    unfold correctedBesselDensityCoefficient printedBesselDensityCoefficient
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,printedBesselDensityCoefficient_eq_quarter s hs]
  norm_num

theorem printed_proposition64_gamma_simplification_fails :
    (1/6:ℝ)≠limitingBesselMomentValue 1 2 := by
  change (1/6:ℝ)≠(1:ℝ)*Gamma ((2-1)/2)*Gamma (1+(1-2)/2)/
    (4*sqrt Real.pi*Gamma (2/2+1)*Gamma (1+(1+2)/2))
  rw [printed_proposition64_rhs_at_one_two]
  norm_num

end CauchyMoments
end
