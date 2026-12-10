module

public import OrbitalBeta.Foundations.PositiveSpikeRow
public import OrbitalBeta.Foundations.Omega



@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

def positiveSpikeOmega (a : ℝ≥0) (c : ℝ) : Omega where
  alphaPlus k := if k = 0 then (a:ℝ) else 0
  alphaMinus _ := 0
  gamma1 := c+(a:ℝ)
  gamma2 := 0
  plus_nonneg k := by split <;> first | exact a.property | exact le_refl 0
  minus_nonneg _ := le_refl 0
  plus_antitone := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · simp only [hj, ite_true, le_refl]
      · simp only [hj, ite_false, ite_true]
        exact a.property
    · have hj : j ≠ 0 := by omega
      simp only [hi,hj,ite_false,le_refl]
  minus_antitone _ _ _ := le_refl 0
  plus_sq_summable := by
    apply summable_of_ne_finset_zero (s := {0})
    intro k hk
    have hk0 : k ≠ 0 := by simpa only [Finset.mem_singleton] using hk
    simp only [hk0,ite_false,zero_pow (by omega : 2 ≠ 0)]
  minus_sq_summable := by simp only [zero_pow (by omega : 2 ≠ 0)]; exact summable_zero
  gamma2_nonneg := le_refl 0

@[simp] theorem positiveSpikeOmega_gamma1 (a : ℝ≥0) (c : ℝ) :
    (positiveSpikeOmega a c).gamma1 = c+(a:ℝ) := rfl

@[simp] theorem positiveSpikeOmega_gamma2 (a : ℝ≥0) (c : ℝ) :
    (positiveSpikeOmega a c).gamma2 = 0 := rfl

@[simp] theorem positiveSpikeOmega_alphaPlus (a : ℝ≥0) (c : ℝ) (k : ℕ) :
    (positiveSpikeOmega a c).alphaPlus k = if k = 0 then (a:ℝ) else 0 := rfl

@[simp] theorem positiveSpikeOmega_alphaMinus (a : ℝ≥0) (c : ℝ) (k : ℕ) :
    (positiveSpikeOmega a c).alphaMinus k = 0 := rfl

end OrbitalBeta.Foundations
