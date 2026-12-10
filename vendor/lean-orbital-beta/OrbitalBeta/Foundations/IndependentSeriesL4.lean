module

public import OrbitalBeta.Foundations.IndependentSeriesL2
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Fourth moments and L4 convergence for centered independent real sums. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators ENNReal NNReal
namespace OrbitalBeta.Foundations
variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}
set_option backward.isDefEq.respectTransparency false
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

theorem integrable_pow_of_memLp_four [IsFiniteMeasure μ] {f : S → ℝ}
    (hf : MemLp f 4 μ) {n : ℕ} (hn : n ≤ 4) : Integrable (fun s => (f s)^n) μ := by
  have hp : MemLp f (n : ℝ≥0∞) μ := hf.mono_exponent (by exact_mod_cast hn)
  have hm : AEStronglyMeasurable (fun s => (f s)^n) μ := by
    exact (continuous_pow n).comp_aestronglyMeasurable hf.aestronglyMeasurable
  apply (integrable_norm_iff hm).mp
  simpa only [norm_pow] using hp.integrable_norm_pow'

theorem memLp_four_iff_integrable_pow_four {f : S → ℝ} (hf : AEStronglyMeasurable f μ) :
    MemLp f 4 μ ↔ Integrable (fun s => (f s)^4) μ := by
  have h := integrable_norm_rpow_iff (p := 4) hf (by norm_num) (by norm_num)
  have habs (y : ℝ) : |y|^4=y^4 := by
    calc
      |y|^4 = (|y|^2)^2 := by ring
      _ = (y^2)^2 := by rw [sq_abs]
      _ = y^4 := by ring
  simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs, habs] using h.symm

theorem integral_pow_four_add_of_independent_centered [IsProbabilityMeasure μ]
    {f g : S → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hfm : ∫ s, f s ∂μ = 0) (hgm : ∫ s, g s ∂μ = 0) (hind : IndepFun f g μ) :
    (∫ s, (f s + g s)^4 ∂μ) = (∫ s, (f s)^4 ∂μ) + (∫ s, (g s)^4 ∂μ) +
      6*(∫ s, (f s)^2 ∂μ)*(∫ s, (g s)^2 ∂μ) := by
  have hi (i j : ℕ) (hi : i ≤ 4) (hj : j ≤ 4) :
      Integrable (fun s => (f s)^i * (g s)^j) μ :=
    (hind.comp (measurable_id.pow_const i) (measurable_id.pow_const j)).integrable_mul
      (integrable_pow_of_memLp_four hf hi) (integrable_pow_of_memLp_four hg hj)
  have he (i j : ℕ) : (∫ s, (f s)^i * (g s)^j ∂μ) =
      (∫ s, (f s)^i ∂μ)*(∫ s, (g s)^j ∂μ) :=
    (hind.comp (measurable_id.pow_const i) (measurable_id.pow_const j)).integral_fun_mul_eq_mul_integral
      (hf.aestronglyMeasurable.pow i) (hg.aestronglyMeasurable.pow j)
  have heq : (fun s => (f s+g s)^4) = (fun s => (f s)^4 + (g s)^4 +
      4*((f s)^3 * g s) + 6*((f s)^2*(g s)^2) + 4*(f s*(g s)^3)) := by funext s; ring
  have h31 : Integrable (fun s => (f s)^3 * g s) μ := by simpa only [pow_one] using hi 3 1 (by omega) (by omega)
  have h13 : Integrable (fun s => f s*(g s)^3) μ := by simpa only [pow_one] using hi 1 3 (by omega) (by omega)
  have h22 := hi 2 2 (by omega) (by omega)
  have h4 : Integrable (fun s => (f s)^4+(g s)^4) μ :=
    (integrable_pow_of_memLp_four hf (le_refl 4)).add (integrable_pow_of_memLp_four hg (le_refl 4))
  have hs3 : Integrable (fun s => (f s)^4+(g s)^4+4*((f s)^3*g s)) μ := h4.add (h31.const_mul 4)
  have hs4 : Integrable (fun s => (f s)^4+(g s)^4+4*((f s)^3*g s)+6*((f s)^2*(g s)^2)) μ :=
    hs3.add (h22.const_mul 6)
  rw [heq, integral_add hs4 (h13.const_mul 4),
    integral_add hs3 (h22.const_mul 6),
    integral_add h4 (h31.const_mul 4),
    integral_add (integrable_pow_of_memLp_four hf (le_refl 4))
      (integrable_pow_of_memLp_four hg (le_refl 4)),
    integral_const_mul, integral_const_mul, integral_const_mul]
  have h31' := he 3 1
  have h13' := he 1 3
  simp only [pow_one, hfm, hgm, mul_zero, zero_mul] at h31' h13'
  rw [h31', h13', he 2 2]
  ring

theorem integral_sq_finset_sum_of_independent_centered_index [IsProbabilityMeasure μ]
    {ι : Type*} {X : ι → S → ℝ} (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ s, X n s ∂μ = 0) (hind : iIndepFun X μ) (s : Finset ι) :
    (∫ w, (∑ i ∈ s, X i w)^2 ∂μ) = ∑ i ∈ s, ∫ w, (X i w)^2 ∂μ := by
  classical
  have hsLp : MemLp (fun w => ∑ i ∈ s, X i w) 2 μ := memLp_finsetSum s (fun i _ => hLp i)
  have hsmean : (∫ w, ∑ i ∈ s, X i w ∂μ) = 0 := by
    rw [integral_finsetSum s (fun i _ => (hLp i).integrable (by norm_num))]
    simp only [hmean, Finset.sum_const_zero]
  have hv := IndepFun.variance_sum (s := s) (fun i _ => hLp i)
    (fun _ _ _ _ hij => hind.indepFun hij)
  rw [show (∑ i ∈ s, X i) = (fun w => ∑ i ∈ s, X i w) by
    funext w; simp only [Finset.sum_apply]] at hv
  rw [variance_of_integral_eq_zero hsLp.aemeasurable hsmean] at hv
  simpa only [Finset.sum_apply, variance_of_integral_eq_zero (hLp _).aemeasurable (hmean _)] using hv

theorem integral_pow_four_finset_sum_of_independent_centered [IsProbabilityMeasure μ]
    {ι : Type*} {X : ι → S → ℝ} (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 4 μ)
    (hmean : ∀ n, ∫ s, X n s ∂μ = 0) (hind : iIndepFun X μ) (s : Finset ι) :
    (∫ w, (∑ i ∈ s, X i w)^4 ∂μ) =
      3*(∑ i ∈ s, ∫ w, (X i w)^2 ∂μ)^2 +
        ∑ i ∈ s, ((∫ w, (X i w)^4 ∂μ) - 3*(∫ w, (X i w)^2 ∂μ)^2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hsm : (∫ w, ∑ j ∈ s, X j w ∂μ) = 0 := by
      rw [integral_finsetSum _ (fun j _ => (hLp j).integrable (by norm_num))]
      simp only [hmean, Finset.sum_const_zero]
    have hsi : IndepFun (fun w => ∑ j ∈ s, X j w) (X i) μ := by
      have hh := hind.indepFun_finsetSum_of_notMem hXm hi
      have he : (∑ j ∈ s, X j) = (fun w => ∑ j ∈ s, X j w) := by
        funext w
        simp only [Finset.sum_apply]
      rw [he] at hh
      exact hh
    simp only [Finset.sum_insert hi]
    have heq : (fun w => (X i w + ∑ j ∈ s, X j w)^4) =
        (fun w => ((∑ j ∈ s, X j w) + X i w)^4) := by funext w; rw [add_comm]
    rw [heq, integral_pow_four_add_of_independent_centered
      (memLp_finsetSum _ (fun j _ => hLp j)) (hLp i) hsm (hmean i) hsi, ih,
      integral_sq_finset_sum_of_independent_centered_index
        (fun j => (hLp j).mono_exponent (by norm_num)) hmean hind]
    ring

theorem norm_toLp_four_pow {f : S → ℝ} (hf : MemLp f 4 μ) :
    ‖hf.toLp f‖^4 = ∫ w, (f w)^4 ∂μ := by
  have habs (y : ℝ) : |y|^4=y^4 := by
    calc
      |y|^4 = (|y|^2)^2 := by ring
      _ = (y^2)^2 := by rw [sq_abs]
      _ = y^4 := by ring
  rw [Lp.norm_toLp]
  change (lpNorm f 4 μ)^4 = _
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat]
  simp only [Real.rpow_ofNat, Real.norm_eq_abs, habs]
  simpa only [one_div, Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (x := ∫ w, (f w)^4 ∂μ) (integral_nonneg fun w => by positivity) (by norm_num : (4:ℕ) ≠ 0)

theorem eLpNorm_four_le_of_integral_pow_four_le {f : S → ℝ} (hf : MemLp f 4 μ)
    {C : ℝ} (hC : (∫ w, (f w)^4 ∂μ) ≤ C) :
    eLpNorm f 4 μ ≤ ENNReal.ofReal (Real.sqrt (Real.sqrt C)) := by
  rw [← Lp.enorm_toLp hf, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  calc
    ‖hf.toLp f‖ = Real.sqrt (Real.sqrt (‖hf.toLp f‖^4)) := by
      rw [show ‖hf.toLp f‖^4 = (‖hf.toLp f‖^2)^2 by ring,
        Real.sqrt_sq (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
    _ ≤ _ := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (by rwa [norm_toLp_four_pow]))

set_option maxHeartbeats 1000000 in
theorem memLp_four_and_integral_le_of_ae_tendsto
    {f : ℕ → S → ℝ} {g : S → ℝ} (hf : ∀ n, MemLp (f n) 4 μ)
    (hg : AEStronglyMeasurable g μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ n, (∫ w, (f n w)^4 ∂μ) ≤ C)
    (ht : ∀ᵐ w ∂μ, Tendsto (fun n => f n w) atTop (𝓝 (g w))) :
    MemLp g 4 μ ∧ (∫ w, (g w)^4 ∂μ) ≤ C := by
  have he := Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall
    (fun n => eLpNorm_four_le_of_integral_pow_four_le (hf n) (hbound n)))
    (fun n => (hf n).aestronglyMeasurable) hg ht
  have hgLp : MemLp g 4 μ := he.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hgLp, ?_⟩
  have hn : ‖hgLp.toLp g‖ ≤ Real.sqrt (Real.sqrt C) := by
    rw [← Lp.enorm_toLp hgLp, ← ofReal_norm] at he
    exact (ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)).mp he
  rw [← norm_toLp_four_pow hgLp]
  calc
    ‖hgLp.toLp g‖^4 ≤ (Real.sqrt (Real.sqrt C))^4 := pow_le_pow_left₀ (norm_nonneg _) hn 4
    _ = C := by nlinarith [Real.sq_sqrt hC, Real.sq_sqrt (Real.sqrt_nonneg C)]

end OrbitalBeta.Foundations
