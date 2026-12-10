module

public import Mathlib.Probability.Martingale.OptionalStopping
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! The square-integrable maximal estimate, proved from the restricted-tail
form of Doob's inequality in pinned Mathlib. -/

@[expose] public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal ProbabilityTheory

namespace InterlacingDiffusions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

/-- A restricted-tail estimate gives the square-moment maximal estimate. -/
lemma doob_L2_of_restricted_tail [IsFiniteMeasure P] {X Y : Ω → ℝ}
    (hXm : Measurable X) (hYm : Measurable Y)
    (hX0 : ∀ ω, 0 ≤ X ω) (hY0 : ∀ ω, 0 ≤ Y ω)
    (hX2 : MemLp X 2 P) (hY2 : MemLp Y 2 P)
    (htail : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * P {ω | t ≤ X ω} ≤
        ENNReal.ofReal (∫ ω in {ω | t ≤ X ω}, Y ω ∂P)) :
    (∫ ω, (X ω)^2 ∂P) ≤ 4 * ∫ ω, (Y ω)^2 ∂P := by
  let ν := P.withDensity (fun ω => ENNReal.ofReal (Y ω))
  have hν (t : ℝ) : ν {ω | t ≤ X ω} =
      ENNReal.ofReal (∫ ω in {ω | t ≤ X ω}, Y ω ∂P) := by
    dsimp only [ν]
    rw [withDensity_apply _ (measurableSet_le measurable_const hXm)]
    exact (ofReal_integral_eq_lintegral_ofReal
      (hY2.integrable (by norm_num)).integrableOn
      (Eventually.of_forall hY0)).symm
  have hlayer := lintegral_comp_eq_lintegral_meas_le_mul P
    (Eventually.of_forall hX0) hXm.aemeasurable
    (g := fun t : ℝ => 2 * t)
    (fun t ht => (continuous_const.mul continuous_id).intervalIntegrable _ _)
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact mul_nonneg (by norm_num) (le_of_lt ht))
  have hleft : (∫⁻ ω, ENNReal.ofReal ((X ω)^2) ∂P) =
      ∫⁻ t in Ioi 0, P {ω | t ≤ X ω} * ENNReal.ofReal (2 * t) := by
    convert hlayer using 1
    congr 1
    funext ω
    rw [intervalIntegral.integral_const_mul, integral_id]
    congr 1
    ring
  have hbound : (∫⁻ ω, ENNReal.ofReal ((X ω)^2) ∂P) ≤
      2 * ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P := by
    rw [hleft]
    calc
      _ ≤ ∫⁻ t in Ioi 0, 2 * ν {ω | t ≤ X ω} := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have h := htail t ht
        rw [← hν] at h
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
        calc
          _ = 2 * (ENNReal.ofReal t * P {ω | t ≤ X ω}) := by ring
          _ ≤ _ := mul_le_mul_right h 2
      _ = 2 * ∫⁻ ω, ENNReal.ofReal (X ω * Y ω) ∂P := by
        rw [lintegral_const_mul' _ _ (by norm_num) , ← lintegral_eq_lintegral_meas_le ν
          (Eventually.of_forall hX0) hXm.aemeasurable]
        rw [lintegral_withDensity_eq_lintegral_mul P hYm.ennreal_ofReal hXm.ennreal_ofReal]
        congr 1
        apply lintegral_congr
        intro ω
        simp only [Pi.mul_apply, ENNReal.ofReal_mul (hX0 ω), mul_comm]
  have hXY : Integrable (fun ω => X ω * Y ω) P := by
    have hXY1 : MemLp (X * Y) 1 P := hX2.mul hY2
    exact memLp_one_iff_integrable.mp hXY1
  have hreal : (∫ ω, (X ω)^2 ∂P) ≤ 2 * ∫ ω, X ω * Y ω ∂P := by
    rw [← ofReal_integral_eq_lintegral_ofReal hX2.integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg (X ω)),
      ← ofReal_integral_eq_lintegral_ofReal hXY
        (Eventually.of_forall fun ω => mul_nonneg (hX0 ω) (hY0 ω)),
      ← ENNReal.ofReal_ofNat (n := 2),
      ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
      (integral_nonneg fun ω => mul_nonneg (hX0 ω) (hY0 ω)))).mp hbound
  have hquad : (∫ ω, 2 * (X ω * Y ω) ∂P) ≤
      ∫ ω, (X ω)^2 / 2 + 2 * (Y ω)^2 ∂P := by
    apply integral_mono (hXY.const_mul 2)
      ((hX2.integrable_sq.div_const 2).add (hY2.integrable_sq.const_mul 2))
    intro ω
    change 2 * (X ω * Y ω) ≤ X ω ^ 2 / 2 + 2 * Y ω ^ 2
    nlinarith [sq_nonneg (X ω - 2 * Y ω)]
  rw [integral_const_mul, integral_add
    (hX2.integrable_sq.div_const 2) (hY2.integrable_sq.const_mul 2),
    integral_div, integral_const_mul] at hquad
  linarith

/-- A finite maximum of nonnegative square-integrable real functions is square-integrable. -/
lemma finite_max_memLp_two (f : ℕ → Ω → ℝ)
    (hm : ∀ n, Measurable (f n)) (h0 : ∀ n ω, 0 ≤ f n ω)
    (h2 : ∀ n, MemLp (f n) 2 P) (N : ℕ) :
    MemLp (fun ω => (Finset.range (N+1)).sup' Finset.nonempty_range_add_one
      (fun k => f k ω)) 2 P := by
  classical
  have hsum := memLp_finsetSum (Finset.range (N+1)) (fun k hk => h2 k)
  apply hsum.mono'
    (Finset.measurable_range_sup'' (fun k hk => hm k)).aestronglyMeasurable
  apply Eventually.of_forall
  intro ω
  rw [Real.norm_of_nonneg ((h0 0 ω).trans
    (Finset.le_sup' (fun k => f k ω) (by simp : 0 ∈ Finset.range (N+1))))]
  apply Finset.sup'_le
  intro k hk
  exact Finset.single_le_sum (fun j hj => h0 j ω) hk

/-- Doob's square-moment maximal inequality on a finite deterministic grid. -/
lemma finite_doob_L2 [IsFiniteMeasure P]
    (ℱ : Filtration ℕ mΩ) (f : ℕ → Ω → ℝ)
    (hf : Submartingale f ℱ P) (hnonneg : ∀ n ω, 0 ≤ f n ω)
    (h2 : ∀ n, MemLp (f n) 2 P) (N : ℕ) :
    (∫ ω, ((Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
      (fun k => f k ω))^2 ∂P) ≤ 4 * ∫ ω, (f N ω)^2 ∂P := by
  classical
  let X : Ω → ℝ := fun ω => (Finset.range (N + 1)).sup'
    Finset.nonempty_range_add_one (fun k => f k ω)
  have hXm : Measurable X := Finset.measurable_range_sup''
    (fun k hk => (hf.stronglyMeasurable k).measurable.le (ℱ.le k))
  have hX0 : ∀ ω, 0 ≤ X ω := fun ω => (hnonneg 0 ω).trans
    (Finset.le_sup' (fun k => f k ω) (by simp : 0 ∈ Finset.range (N+1)))
  have hsum : MemLp (fun ω => ∑ k ∈ Finset.range (N+1), f k ω) 2 P :=
    memLp_finsetSum _ (fun k hk => h2 k)
  have hX2 : MemLp X 2 P := hsum.mono' hXm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by
      rw [Real.norm_of_nonneg (hX0 ω)]
      apply Finset.sup'_le
      intro k hk
      exact Finset.single_le_sum (fun j hj => hnonneg j ω) hk)
  apply doob_L2_of_restricted_tail hXm
    ((hf.stronglyMeasurable N).measurable.le (ℱ.le N)) hX0 (hnonneg N) hX2 (h2 N)
  intro t ht
  have hmax := maximal_ineq hf (fun n ω => hnonneg n ω) (ε := t.toNNReal) N
  simpa only [Real.coe_toNNReal t ht.le, ENNReal.ofReal, X] using hmax

end InterlacingDiffusions
