module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic

/-! Dimension-free L¹ comparison of finite quadratic sums from actual L² inputs. -/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal BigOperators Topology

namespace LaguerreGeneral.Internal

lemma real_integral_abs_mul_le_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ ω, |f ω * g ω| ∂P) ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂P) * Real.sqrt (∫ ω, g ω ^ 2 ∂P) := by
  have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) P := by simpa only [ENNReal.ofReal_ofNat] using hf
  have hg' : MemLp g (ENNReal.ofReal (2 : ℝ)) P := by simpa only [ENNReal.ofReal_ofNat] using hg
  have h := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hf' hg'
  simpa only [Real.rpow_two, Real.norm_eq_abs, sq_abs, ← Real.sqrt_eq_rpow, ← abs_mul] using h

lemma finite_quadratic_difference_integrable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 P) (hB : ∀ i, MemLp (B i) 2 P) (N : ℕ) :
    Integrable (fun ω => ∑ i ∈ Finset.range N, |A i ω ^ 2 - B i ω ^ 2|) P := by
  apply integrable_finsetSum
  intro i _
  have hi : Integrable (fun ω => A i ω ^ 2 - B i ω ^ 2) P :=
    (hA i).integrable_sq.sub (hB i).integrable_sq
  simpa only [Real.norm_eq_abs] using hi.norm

lemma finite_quadratic_error_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → Ω → ℝ) (hA : ∀ i, MemLp (A i) 2 P) (hB : ∀ i, MemLp (B i) 2 P) (N : ℕ) :
    (∫ ω, ∑ i ∈ Finset.range N, |A i ω ^ 2 - B i ω ^ 2| ∂P) ≤
      Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, (A i ω - B i ω) ^ 2 ∂P) *
        Real.sqrt (∫ ω, ∑ i ∈ Finset.range N, (A i ω + B i ω) ^ 2 ∂P) := by
  have hInt (i : ℕ) : Integrable (fun ω => |A i ω ^ 2 - B i ω ^ 2|) P := by
    have hi : Integrable (fun ω => A i ω ^ 2 - B i ω ^ 2) P :=
      (hA i).integrable_sq.sub (hB i).integrable_sq
    simpa only [Real.norm_eq_abs] using hi.norm
  have hD (i : ℕ) : Integrable (fun ω => (A i ω - B i ω) ^ 2) P :=
    ((hA i).sub (hB i)).integrable_sq
  have hS (i : ℕ) : Integrable (fun ω => (A i ω + B i ω) ^ 2) P :=
    ((hA i).add (hB i)).integrable_sq
  rw [integral_finsetSum _ (fun i _ => hInt i), integral_finsetSum _ (fun i _ => hD i),
    integral_finsetSum _ (fun i _ => hS i)]
  calc
    _ ≤ ∑ i ∈ Finset.range N,
        Real.sqrt (∫ ω, (A i ω - B i ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (A i ω + B i ω) ^ 2 ∂P) := by
      apply Finset.sum_le_sum
      intro i _
      have heq : (fun ω => |A i ω ^ 2 - B i ω ^ 2|) =
          fun ω => |(A i ω - B i ω) * (A i ω + B i ω)| := by
        funext ω
        congr 1
        ring
      rw [heq]
      simpa only [Pi.sub_apply, Pi.add_apply] using
        real_integral_abs_mul_le_sqrt ((hA i).sub (hB i)) ((hA i).add (hB i))
    _ ≤ _ := Real.sum_sqrt_mul_sqrt_le _
      (fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (fun _ => integral_nonneg (fun _ => sq_nonneg _))

lemma finite_quadratic_error_tendsto_of_energy {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (A B : ℕ → ℕ → Ω → ℝ) (hA : ∀ n i, MemLp (A n i) 2 P)
    (hB : ∀ n i, MemLp (B n i) 2 P) (N : ℕ → ℕ) (C : ℝ≥0)
    (hErr : Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (N n), (A n i ω - B n i ω) ^ 2 ∂P)
      atTop (nhds 0))
    (hEnergy : ∀ n, (∫ ω, ∑ i ∈ Finset.range (N n), (A n i ω + B n i ω) ^ 2 ∂P) ≤ (C : ℝ)) :
    Tendsto (fun n => ∫ ω, ∑ i ∈ Finset.range (N n), |A n i ω ^ 2 - B n i ω ^ 2| ∂P)
      atTop (nhds 0) := by
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _)))
    (fun n => (finite_quadratic_error_integral_le (A n) (B n) (hA n) (hB n) (N n)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEnergy n)) (Real.sqrt_nonneg _)))
  have h := ((Real.continuous_sqrt.tendsto 0).comp hErr).mul_const (Real.sqrt (C : ℝ))
  simpa only [Function.comp_def, Real.sqrt_zero, zero_mul] using h

end LaguerreGeneral.Internal
