module

public import MatrixBougerol.RowNormDecay
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.MeasureTheory.Integral.Asymptotics

/-! Actual ordinary integrability consequences of a pathwise exponential
matrix envelope. These deterministic path lemmas impose no expected moments. -/

@[expose] public section

open Set Filter Matrix MeasureTheory Asymptotics
open scoped NNReal Topology BigOperators Matrix.Norms.L2Operator

namespace MatrixBougerol.RowNormDecayIntegrability

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Every positive integer power of the actual operator norm is integrable
in ordinary time under a continuous path's eventual exponential envelope. -/
theorem integrableOn_norm_pow_of_exponential_decay
    (M : ℝ≥0 → Matrix n n ℂ) (hM : Continuous M) (c : ℝ) (hc : 0 < c)
    (hdecay : ∀ᶠ t : ℝ≥0 in atTop, ‖M t‖ ≤ Real.exp (-c * (t : ℝ)))
    (k : ℕ) (hk : 0 < k) :
    IntegrableOn (fun t : ℝ => ‖M t.toNNReal‖ ^ k) (Ici 0) volume := by
  have hfc : Continuous (fun t : ℝ => ‖M t.toNNReal‖ ^ k) :=
    (hM.comp continuous_real_toNNReal).norm.pow k
  have hO : (fun t : ℝ => ‖M t.toNNReal‖ ^ k) =O[atTop]
      (fun t : ℝ => Real.exp (-((k : ℝ) * c) * t)) := by
    apply IsBigO.of_bound 1
    filter_upwards [tendsto_real_toNNReal_atTop.eventually hdecay,
      eventually_ge_atTop (0 : ℝ)] with t hd ht
    rw [Real.coe_toNNReal t ht] at hd
    simp only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) k),
      abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (Real.exp (-c * t)) ^ k := pow_le_pow_left₀ (norm_nonneg _) hd k
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; ring
  have hk' : 0 < (k : ℝ) * c := mul_pos (by exact_mod_cast hk) hc
  exact (hfc.continuousOn.locallyIntegrableOn measurableSet_Ici).integrableOn_of_isBigO_atTop
    hO ⟨Ioi 0, Ioi_mem_atTop 0, exp_neg_integrableOn_Ioi 0 hk'⟩

/-- The actual matrix drift integrand M M† is Bochner integrable over the
whole nonnegative time line, not merely formally bounded. -/
theorem integrableOn_mul_conjTranspose_of_exponential_decay
    (M : ℝ≥0 → Matrix n n ℂ) (hM : Continuous M) (c : ℝ) (hc : 0 < c)
    (hdecay : ∀ᶠ t : ℝ≥0 in atTop, ‖M t‖ ≤ Real.exp (-c * (t : ℝ))) :
    IntegrableOn (fun t : ℝ => M t.toNNReal * (M t.toNNReal)ᴴ) (Ici 0) volume := by
  have h2 := integrableOn_norm_pow_of_exponential_decay M hM c hc hdecay 2 (by decide)
  apply h2.mono' ((hM.comp continuous_real_toNNReal).mul
    (hM.comp continuous_real_toNNReal).matrix_conjTranspose).aestronglyMeasurable.restrict
  exact Eventually.of_forall fun t => by
    change ‖M t.toNNReal * (M t.toNNReal)ᴴ‖ ≤ ‖M t.toNNReal‖ ^ 2
    simpa only [Matrix.l2_opNorm_conjTranspose, pow_two] using
      norm_mul_le (M t.toNNReal) (M t.toNNReal)ᴴ

end MatrixBougerol.RowNormDecayIntegrability
