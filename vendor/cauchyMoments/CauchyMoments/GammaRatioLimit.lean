module
public import CauchyMoments.MomentHahnIdentification
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Actual Gamma-ratio asymptotics from Euler's proved Gamma sequence. -/

public section
noncomputable section
open Filter Topology
namespace CauchyMoments

theorem realGamma_add_nat_eq_prod (a : ℝ) (ha : 0<a) (n : ℕ) :
    Real.Gamma (a+(n:ℝ))=Real.Gamma a*∏ j ∈ Finset.range n,(a+(j:ℝ)) := by
  induction n with
  | zero => simp only [Nat.cast_zero,add_zero,Finset.prod_range_zero,mul_one]
  | succ n ih =>
    rw [Nat.cast_succ,←add_assoc,Real.Gamma_add_one (ne_of_gt (by positivity : 0<a+(n:ℝ))),ih,Finset.prod_range_succ]
    ring

theorem realGammaSeq_eq_ratio (a : ℝ) (ha : 0<a) (n : ℕ) :
    Real.GammaSeq a n=(n:ℝ)^a*(n.factorial:ℝ)*Real.Gamma a/Real.Gamma (a+(n:ℝ)+1) := by
  rw [show a+(n:ℝ)+1=a+((n+1:ℕ):ℝ) by push_cast; ring,realGamma_add_nat_eq_prod a ha (n+1),Real.GammaSeq]
  have hg : Real.Gamma a≠0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

/-- The actual positive-real Gamma ratio, with no assumed asymptotic formula. -/
theorem tendsto_realGamma_ratio (a : ℝ) (ha : 0<a) :
    Tendsto (fun n : ℕ => Real.Gamma ((n:ℝ)+a)/(Real.Gamma (n:ℝ)*(n:ℝ)^a)) atTop (𝓝 1) := by
  have ht := ((tendsto_const_nhds (x := Real.Gamma a)).div (Real.GammaSeq_tendsto_Gamma a) (Real.Gamma_pos_of_pos ha).ne').mul
    (tendsto_natCast_div_add_atTop a : Tendsto (fun n : ℕ => (n:ℝ)/((n:ℝ)+a)) atTop (𝓝 1))
  rw [div_self (Real.Gamma_pos_of_pos ha).ne',one_mul] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  dsimp only [Pi.div_apply] at *
  have hnR : 0<(n:ℝ) := by exact_mod_cast hn
  have hgn : Real.Gamma (n:ℝ)≠0 := (Real.Gamma_pos_of_pos hnR).ne'
  have hga : Real.Gamma ((n:ℝ)+a)≠0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hna : (n:ℝ)+a≠0 := ne_of_gt (by positivity)
  have hp : (n:ℝ)^a≠0 := (Real.rpow_pos_of_pos hnR a).ne'
  rw [realGammaSeq_eq_ratio a ha n,show a+(n:ℝ)+1=((n:ℝ)+a)+1 by ring,
    Real.Gamma_add_one hna,show (n.factorial:ℝ)=Real.Gamma ((n:ℝ)+1) by rw [Real.Gamma_nat_eq_factorial],
    Real.Gamma_add_one hnR.ne']
  have hG : Real.Gamma a≠0 := (Real.Gamma_pos_of_pos ha).ne'
  field_simp

end CauchyMoments
end
