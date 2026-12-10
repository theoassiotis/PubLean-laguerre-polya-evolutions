module

public import LaguerreGeneral.Internal.SimplexBetaIntegral
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators ENNReal
open MeasureTheory ProbabilityTheory Set

namespace LaguerreGeneral.Internal

/-- An unnormalized simplex power weight, with the final coordinate allowed a
separate exponent so that integration in one coordinate closes an induction. -/
noncomputable def simplexPowerWeight (n : ℕ) (a b : ℝ) (u : Fin n → ℝ) : ℝ :=
  (∏ i, (u i) ^ (a - 1)) * (1 - ∑ i, u i) ^ (b - 1)

lemma isOpen_openWeightSimplex (n : ℕ) : IsOpen (openWeightSimplex n) := by
  change IsOpen ({u : Fin n → ℝ | ∀ i, 0 < u i} ∩ {u | (∑ i, u i) < 1})
  apply IsOpen.inter
  · simp_rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite (fun i => isOpen_lt continuous_const (continuous_apply i))
  · exact isOpen_lt (by fun_prop) continuous_const

lemma measurable_simplexPowerWeight (n : ℕ) (a b : ℝ) :
    Measurable (simplexPowerWeight n a b) := by
  unfold simplexPowerWeight
  fun_prop

lemma mem_openWeightSimplex_cons (n : ℕ) (t : ℝ) (u : Fin n → ℝ) :
    Fin.cons t u ∈ openWeightSimplex (n + 1) ↔
      u ∈ openWeightSimplex n ∧ t ∈ Ioo (0 : ℝ) (1 - ∑ i, u i) := by
  unfold openWeightSimplex
  simp only [Set.mem_ofPred_eq, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.sum_univ_succ, Set.mem_Ioo]
  constructor
  · rintro ⟨⟨ht, hu⟩, hsum⟩
    exact ⟨⟨hu, by linarith only [ht, hsum]⟩, ht, by linarith only [hsum]⟩
  · rintro ⟨⟨hu, _⟩, ht, hsum⟩
    exact ⟨⟨ht, hu⟩, by linarith only [hsum]⟩

/-- Tonelli with the first Fin coordinate separated from the remaining tuple. -/
lemma lintegral_fin_cons (n : ℕ) (f : (Fin (n + 1) → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ z, f z = ∫⁻ u : Fin n → ℝ, ∫⁻ t : ℝ, f (Fin.cons t u) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0).symm
  have h := he.lintegral_comp_emb e.symm.measurableEmbedding f
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Fin.zero_succAbove] at h
  rw [← h]
  change (∫⁻ p : ℝ × (Fin n → ℝ), f (Fin.cons p.1 p.2)) = _
  exact lintegral_prod_symm _ (hf.comp (by fun_prop)).aemeasurable

lemma simplex_slice_integral (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (u : Fin n → ℝ) :
    ∫⁻ t : ℝ, (openWeightSimplex (n + 1)).indicator
      (fun z => ENNReal.ofReal (simplexPowerWeight (n + 1) a b z)) (Fin.cons t u) =
      ENNReal.ofReal (beta a b) * (openWeightSimplex n).indicator
        (fun u => ENNReal.ofReal (simplexPowerWeight n a (a + b) u)) u := by
  by_cases hu : u ∈ openWeightSimplex n
  · have hs : 0 < 1 - ∑ i, u i := sub_pos.mpr hu.2
    have hprod : 0 ≤ ∏ i : Fin n, (u i) ^ (a - 1) :=
      Finset.prod_nonneg (fun i _ => Real.rpow_nonneg (hu.1 i).le _)
    have hpoint (t : ℝ) : (openWeightSimplex (n + 1)).indicator
        (fun z => ENNReal.ofReal (simplexPowerWeight (n + 1) a b z)) (Fin.cons t u) =
        (Ioo (0 : ℝ) (1 - ∑ i, u i)).indicator
          (fun t => ENNReal.ofReal (∏ i : Fin n, (u i) ^ (a - 1)) *
            ENNReal.ofReal (t ^ (a - 1) * (1 - ∑ i, u i - t) ^ (b - 1))) t := by
      by_cases ht : t ∈ Ioo (0 : ℝ) (1 - ∑ i, u i)
      · rw [Set.indicator_of_mem ((mem_openWeightSimplex_cons n t u).mpr ⟨hu, ht⟩),
          Set.indicator_of_mem ht, ← ENNReal.ofReal_mul hprod]
        congr 1
        unfold simplexPowerWeight
        rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        rw [show 1 - (t + ∑ i, u i) = 1 - ∑ i, u i - t by ring]
        ring
      · rw [Set.indicator_of_notMem (fun h => ht ((mem_openWeightSimplex_cons n t u).mp h).2),
          Set.indicator_of_notMem ht]
    simp_rw [hpoint]
    rw [lintegral_indicator measurableSet_Ioo, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_scaled_beta_power a b _ ha hb hs, Set.indicator_of_mem hu,
      ← ENNReal.ofReal_mul hprod, ← ENNReal.ofReal_mul (beta_pos ha hb).le]
    congr 1
    unfold simplexPowerWeight
    ring
  · have hpoint (t : ℝ) : (openWeightSimplex (n + 1)).indicator
        (fun z => ENNReal.ofReal (simplexPowerWeight (n + 1) a b z)) (Fin.cons t u) = 0 :=
      Set.indicator_of_notMem (fun h => hu ((mem_openWeightSimplex_cons n t u).mp h).1) _
    simp_rw [hpoint]
    rw [lintegral_zero, Set.indicator_of_notMem hu, mul_zero]

lemma simplex_power_integral_recurrence (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in openWeightSimplex (n + 1), ENNReal.ofReal (simplexPowerWeight (n + 1) a b u) =
      ENNReal.ofReal (beta a b) *
        ∫⁻ u in openWeightSimplex n, ENNReal.ofReal (simplexPowerWeight n a (a + b) u) := by
  rw [← lintegral_indicator (isOpen_openWeightSimplex (n + 1)).measurableSet,
    lintegral_fin_cons n _
      ((measurable_simplexPowerWeight (n + 1) a b).ennreal_ofReal.indicator
        (isOpen_openWeightSimplex (n + 1)).measurableSet)]
  simp_rw [simplex_slice_integral n a b ha hb]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_indicator (isOpen_openWeightSimplex n).measurableSet]

/-- The full simplex power integral, proved by Tonelli and the scalar Beta integral. -/
lemma simplex_power_integral (n : ℕ) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫⁻ u in openWeightSimplex n, ENNReal.ofReal (simplexPowerWeight n a b u) =
      ENNReal.ofReal (Real.Gamma a ^ n * Real.Gamma b / Real.Gamma ((n : ℝ) * a + b)) := by
  induction n generalizing b with
  | zero =>
    have hs : openWeightSimplex 0 = Set.univ := by
      ext u
      simp only [openWeightSimplex, Set.mem_ofPred_eq, Fin.forall_fin_zero,
        Fin.sum_univ_zero, zero_lt_one, and_self, Set.mem_univ]
    rw [hs]
    simp only [simplexPowerWeight, Fin.prod_univ_zero, Fin.sum_univ_zero,
      sub_zero, Real.one_rpow, mul_one, ENNReal.ofReal_one, Measure.restrict_univ,
      lintegral_one,
      pow_zero, Nat.cast_zero, zero_mul, zero_add, one_mul,
      div_self (Real.Gamma_pos_of_pos hb).ne', ENNReal.ofReal_one]
    rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.dirac (0 : Fin 0 → ℝ) from
      Measure.volume_pi_eq_dirac _]
    exact Measure.dirac_apply_of_mem (Set.mem_univ _)
  | succ n ih =>
    rw [simplex_power_integral_recurrence n a b ha hb, ih (a + b) (add_pos ha hb),
      ← ENNReal.ofReal_mul (beta_pos ha hb).le]
    congr 1
    have hden : (n : ℝ) * a + (a + b) = ((n + 1 : ℕ) : ℝ) * a + b := by
      push_cast
      ring
    rw [hden]
    unfold beta
    rw [pow_succ]
    field_simp [(Real.Gamma_pos_of_pos (add_pos ha hb)).ne']

/-- The normalized symmetric Dirichlet density has mass one in ordinary
n-coordinate simplex Lebesgue measure, for every positive shape parameter. -/
lemma lintegral_simplexDensityExpr_eq_one (n : ℕ) (θ : ℝ) (hθ : 0 < θ) :
    ∫⁻ u in openWeightSimplex n, ENNReal.ofReal (simplexDensityExpr n θ u) = 1 := by
  have hGamma : 0 < Real.Gamma θ := Real.Gamma_pos_of_pos hθ
  have harg : 0 < θ * ((n : ℝ) + 1) := mul_pos hθ (by positivity)
  have hc : 0 ≤ Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1) :=
    (div_pos (Real.Gamma_pos_of_pos harg) (pow_pos hGamma _)).le
  have hpoint (u : Fin n → ℝ) : ENNReal.ofReal (simplexDensityExpr n θ u) =
      ENNReal.ofReal (Real.Gamma (θ * ((n : ℝ) + 1)) / Real.Gamma θ ^ (n + 1)) *
        ENNReal.ofReal (simplexPowerWeight n θ θ u) := by
    rw [← ENNReal.ofReal_mul hc]
    congr 1
    unfold simplexDensityExpr simplexPowerWeight
    ring
  simp_rw [hpoint]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, simplex_power_integral n θ θ hθ hθ,
    ← ENNReal.ofReal_mul hc]
  have hargEq : θ * ((n : ℝ) + 1) = (n : ℝ) * θ + θ := by ring
  rw [hargEq, pow_succ]
  have hden : Real.Gamma ((n : ℝ) * θ + θ) ≠ 0 := by
    rw [← hargEq]
    exact (Real.Gamma_pos_of_pos harg).ne'
  have hcancel : Real.Gamma ((n : ℝ) * θ + θ) / (Real.Gamma θ ^ n * Real.Gamma θ) *
      (Real.Gamma θ ^ n * Real.Gamma θ / Real.Gamma ((n : ℝ) * θ + θ)) = 1 := by
    field_simp [hGamma.ne', hden]
  rw [hcancel, ENNReal.ofReal_one]

end LaguerreGeneral.Internal
