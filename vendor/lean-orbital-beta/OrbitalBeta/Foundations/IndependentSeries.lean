module

public import OrbitalBeta.Draft.Definitions
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Moments.Variance

/-!
Almost sure natural-order convergence of centered independent real series
with summable second moments. The proof uses the natural filtration and the
L1-bounded martingale convergence theorem, with its bound derived from L2.
-/
@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology ENNReal NNReal

namespace OrbitalBeta.Foundations

variable {S : Type*} {mS : MeasurableSpace S} {μ : Measure S}
variable {X : ℕ → S → ℝ}

theorem integral_sq_finset_sum_of_independent_centered [IsProbabilityMeasure μ]
    (hLp : ∀ n, MemLp (X n) 2 μ) (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0)
    (hind : iIndepFun X μ) (s : Finset ℕ) :
    (∫ ω, (∑ i ∈ s, X i ω)^2 ∂μ) =
      ∑ i ∈ s, ∫ ω, (X i ω)^2 ∂μ := by
  have hsLp : MemLp (fun ω => ∑ i ∈ s, X i ω) 2 μ :=
    memLp_finsetSum s fun i _ => hLp i
  have hsmean : (∫ ω, ∑ i ∈ s, X i ω ∂μ) = 0 := by
    rw [integral_finsetSum s (fun i _ => (hLp i).integrable (by norm_num))]
    simp only [hmean, Finset.sum_const_zero]
  have hv := IndepFun.variance_sum (s := s) (fun i _ => hLp i)
    (fun _ _ _ _ hij => hind.indepFun hij)
  rw [show (∑ i ∈ s, X i) = (fun ω => ∑ i ∈ s, X i ω) by
    funext ω; simp only [Finset.sum_apply]] at hv
  rw [variance_of_integral_eq_zero hsLp.aemeasurable hsmean] at hv
  simpa only [Finset.sum_apply, variance_of_integral_eq_zero (hLp _).aemeasurable (hmean _)] using hv

/-- Inclusive sums use the natural history at time `n`; the next increment
is independent of that history. -/
theorem martingale_sum_range_succ_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, StronglyMeasurable (X n))
    (hXi : ∀ n, Integrable (X n) μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ) :
    Martingale (fun n ω => ∑ i ∈ Finset.range (n + 1), X i ω)
      (Filtration.natural X hXm) μ := by
  have hadp : StronglyAdapted (Filtration.natural X hXm)
      (fun n ω => ∑ i ∈ Finset.range (n + 1), X i ω) := by
    intro n
    apply Finset.stronglyMeasurable_fun_sum
    intro i hi
    exact (Filtration.stronglyAdapted_natural hXm).stronglyMeasurable_le
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  apply martingale_of_condExp_sub_eq_zero_nat hadp
    (fun n => integrable_finsetSum _ fun i _ => hXi i)
  intro n
  have heq : (fun ω => (∑ i ∈ Finset.range (n + 1 + 1), X i ω) -
      ∑ i ∈ Finset.range (n + 1), X i ω) = X (n + 1) := by
    funext ω
    simp only [Finset.sum_range_succ, add_sub_cancel_left]
  change μ[(fun ω => (∑ i ∈ Finset.range (n + 1 + 1), X i ω) -
    ∑ i ∈ Finset.range (n + 1), X i ω) | Filtration.natural X hXm n] =ᵐ[μ] 0
  rw [heq]
  change μ[X (n + 1) | Filtration.natural X hXm n] =ᵐ[μ] (fun _ => (0 : ℝ))
  simpa only [hmean] using
    hind.condExp_natural_ae_eq_of_lt hXm n.lt_succ_self

theorem eLpNorm_one_sum_range_bdd_of_summable_secondMoments [IsProbabilityMeasure μ]
    (hLp : ∀ n, MemLp (X n) 2 μ) (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0)
    (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    ∃ R : ℝ≥0, ∀ n, eLpNorm (fun ω => ∑ i ∈ Finset.range n, X i ω) 1 μ ≤ R := by
  let C : ℝ := ∑' n, ∫ ω, (X n ω)^2 ∂μ
  have hC : 0 ≤ C := tsum_nonneg fun n => integral_nonneg fun ω => sq_nonneg _
  refine ⟨⟨C + 1, by positivity⟩, ?_⟩
  intro n
  have hnLp : MemLp (fun ω => ∑ i ∈ Finset.range n, X i ω) 2 μ :=
    memLp_finsetSum _ fun i _ => hLp i
  have hni := hnLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  rw [eLpNorm_one_eq_lintegral_enorm hni.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_enorm hni]
  apply (ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top).mpr
  change (∫ ω, ‖∑ i ∈ Finset.range n, X i ω‖ ∂μ) ≤ C + 1
  have hb : (∫ ω, (∑ i ∈ Finset.range n, X i ω)^2 ∂μ) ≤ C := by
    rw [integral_sq_finset_sum_of_independent_centered hLp hmean hind]
    exact hsum.sum_le_tsum _ fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hm := integral_mono hni.norm (hnLp.integrable_sq.add (integrable_const (1 : ℝ)))
    (fun ω => show ‖∑ i ∈ Finset.range n, X i ω‖ ≤
      (∑ i ∈ Finset.range n, X i ω)^2 + 1 by
      rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|∑ i ∈ Finset.range n, X i ω| - 1),
        sq_abs (∑ i ∈ Finset.range n, X i ω)])
  simp only [Pi.add_apply] at hm
  rw [integral_add hnLp.integrable_sq (integrable_const (1 : ℝ)), integral_const] at hm
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm
  linarith

theorem ae_naturalConverges_of_independent_centered [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => ∫ ω, (X n ω)^2 ∂μ)) :
    ∀ᵐ ω ∂μ, Draft.NaturalConverges (fun n => X n ω) := by
  obtain ⟨R, hR⟩ := eLpNorm_one_sum_range_bdd_of_summable_secondMoments hLp hmean hind hsum
  have hmart := martingale_sum_range_succ_of_independent_centered
    (fun n => (hXm n).stronglyMeasurable) (fun n => (hLp n).integrable (by norm_num)) hmean hind
  filter_upwards [hmart.submartingale.exists_ae_tendsto_of_bdd (fun n => hR (n + 1))] with ω hω
  obtain ⟨c, hc⟩ := hω
  exact ⟨c, (tendsto_add_atTop_iff_nat 1).mp hc⟩

theorem ae_naturalConverges_of_independent_centered_variance [IsProbabilityMeasure μ]
    (hXm : ∀ n, Measurable (X n)) (hLp : ∀ n, MemLp (X n) 2 μ)
    (hmean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hind : iIndepFun X μ)
    (hsum : Summable (fun n => variance (X n) μ)) :
    ∀ᵐ ω ∂μ, Draft.NaturalConverges (fun n => X n ω) := by
  apply ae_naturalConverges_of_independent_centered hXm hLp hmean hind
  simpa only [variance_of_integral_eq_zero (hLp _).aemeasurable (hmean _)] using hsum

end OrbitalBeta.Foundations
