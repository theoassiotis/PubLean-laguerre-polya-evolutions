module
public import CauchyMoments.BesselSonineSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Actual Sonine-series term integrals and a summable norm-integral bound. -/

public section
noncomputable section
open MeasureTheory Set
namespace CauchyMoments

theorem integrableOn_sonineBesselSeriesTerm (a x : ℝ) (n : ℕ) (ha : 0<a) :
    IntegrableOn (sonineBesselSeriesTerm a x n) (Ioi 0) := by
  have h := (integrableOn_quadraticPower (a+(n:ℝ)+1) (by linarith [Nat.cast_nonneg (α := ℝ) n])).const_mul
    (x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ))))
  unfold sonineBesselSeriesTerm
  rw [show -(a+(n:ℝ)+1)= -a-(n:ℝ)-1 by ring] at h
  exact h

theorem integral_sonineBesselSeriesTerm (a x : ℝ) (n : ℕ) (ha : 0<a) :
    (∫ t : ℝ in Ioi 0,sonineBesselSeriesTerm a x n t)=
      (x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ))))*
        (Real.sqrt Real.pi*Real.Gamma (a+(n:ℝ)+1/2)/(2*Real.Gamma (a+(n:ℝ)+1))) := by
  unfold sonineBesselSeriesTerm
  rw [show -a-(n:ℝ)-1= -(a+(n:ℝ)+1) by ring,integral_const_mul,
    integral_quadraticPower _ (by linarith [Nat.cast_nonneg (α := ℝ) n]),show a+(n:ℝ)+1-1/2=a+(n:ℝ)+1/2 by ring]

theorem scaled_integral_sonineBesselSeriesTerm (a x : ℝ) (n : ℕ) (ha : 0<a) :
    (2/Real.pi)*(∫ t : ℝ in Ioi 0,sonineBesselSeriesTerm a x n t)=
      (x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+(n:ℝ)+1)))*
        (Real.Gamma (a+(n:ℝ)+1/2)/(Real.sqrt Real.pi*Real.Gamma (a+(n:ℝ)+1))) := by
  rw [integral_sonineBesselSeriesTerm a x n ha,show 2*a+1+(n:ℝ)=2*a+(n:ℝ)+1 by ring]
  have hp : Real.sqrt Real.pi≠0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  nth_rw 1 [←Real.sq_sqrt Real.pi_pos.le]
  field_simp

/-- The actual integrals of term norms are summable, by comparison with
one integrable quadratic weight and an absolutely convergent entire series. -/
theorem summable_integral_norm_sonineBesselSeriesTerm (a x : ℝ) (ha : 0<a) :
    Summable (fun n : ℕ => ∫ t : ℝ in Ioi 0,‖sonineBesselSeriesTerm a x n t‖) := by
  let c : ℕ → ℝ := fun n => x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ)))
  have hc : Summable (fun n : ℕ => ‖c n‖) := by
    have h := (summable_norm_real_regularized0F1 (2*a+1) (-(x^2)) (by positivity)).mul_left ‖x^(2*a)‖
    apply h.congr
    intro n
    dsimp [c]
    rw [show x^(2*a)*(-(x^2))^n/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ)))=
      x^(2*a)*((1/((n.factorial:ℝ)*Real.Gamma (2*a+1+(n:ℝ))))*(-(x^2))^n) by ring]
    simp only [abs_mul]
  have hi := integrableOn_quadraticPower (a+1) (by linarith)
  apply (hc.mul_right (∫ t : ℝ in Ioi 0,(1+t^2)^(-(a+1)))).of_nonneg_of_le
    (fun n => integral_nonneg (fun _ => norm_nonneg _))
  intro n
  have hn := integrableOn_sonineBesselSeriesTerm a x n ha
  calc
    _ ≤ ∫ t : ℝ in Ioi 0,‖c n‖*(1+t^2)^(-(a+1)) := by
      apply integral_mono_ae hn.norm (hi.const_mul ‖c n‖)
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t _
      change ‖c n*(1+t^2)^(-a-(n:ℝ)-1)‖≤‖c n‖*(1+t^2)^(-(a+1))
      rw [norm_mul,Real.norm_eq_abs (r := (1+t^2)^(-a-(n:ℝ)-1)),
        abs_of_pos (Real.rpow_pos_of_pos (by positivity) _)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        (by nlinarith only [sq_nonneg t] : (1:ℝ)≤1+t^2) (by linarith [Nat.cast_nonneg (α := ℝ) n])) (norm_nonneg _)
    _ = _ := by rw [integral_const_mul]

end CauchyMoments
end
