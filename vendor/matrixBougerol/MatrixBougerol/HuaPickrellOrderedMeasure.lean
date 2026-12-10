module

public import MatrixBougerol.HuaPickrellIntegrability
public import CauchyMoments.SymmetricChamberIntegration
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The increasing-chamber Hua–Pickrell probability measure

Equation (5) uses the weak increasing chamber. The imported permutation
partition theorem uses the strict increasing chamber. Their density integrals
agree pointwise after inserting indicators, because the Vandermonde vanishes
on every collision. The chamber normalizer is the labeled normalizer divided
by `N!`; the resulting literal density measure has mass one throughout the
paper's complex-parameter range. No eigenvalue pushforward is asserted here.
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MatrixBougerol.HuaPickrellOrdered

open ChamberDensity HuaPickrellIntegrability

theorem eigenvalueWeight_zero_of_not_injective (s : ℂ) (N : ℕ)
    (x : Fin N → ℝ) (hx : ¬Function.Injective x) : eigenvalueWeight s N x = 0 := by
  have hv : vandermonde x = 0 :=
    CauchyMoments.eigenvalueVandermonde_eq_zero_of_not_injective x hx
  simp only [eigenvalueWeight, hv, zero_pow (by decide : 2 ≠ 0), zero_mul]

theorem eigenvalueWeight_comp_perm (s : ℂ) (N : ℕ)
    (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    eigenvalueWeight s N (x ∘ σ) = eigenvalueWeight s N x := by
  have hv : vandermonde (x ∘ σ) ^ 2 = vandermonde x ^ 2 :=
    CauchyMoments.eigenvalueVandermonde_sq_comp_perm x σ
  rw [eigenvalueWeight, eigenvalueWeight, hv]
  congr 1
  exact Equiv.prod_comp σ (fun i => scalarWeight s N (x i))

theorem increasing_indicator_eq_ascending_indicator (s : ℂ) (N : ℕ) :
    (increasingChamber N).indicator (eigenvalueWeight s N) =
      (CauchyMoments.ascendingChamber N).indicator (eigenvalueWeight s N) := by
  funext x
  by_cases hm : Monotone x
  · by_cases hi : Function.Injective x
    · have hs : StrictMono x := hm.strictMono_iff_injective.mpr hi
      exact (Set.indicator_of_mem hm _).trans (Set.indicator_of_mem hs _).symm
    · have hs : ¬StrictMono x := fun h => hi h.injective
      have hmi : x ∈ increasingChamber N := hm
      have hsi : x ∉ CauchyMoments.ascendingChamber N := hs
      rw [Set.indicator_of_mem hmi, Set.indicator_of_notMem hsi,
        eigenvalueWeight_zero_of_not_injective s N x hi]
  · have hs : ¬StrictMono x := fun h => hm h.monotone
    have hmi : x ∉ increasingChamber N := hm
    have hsi : x ∉ CauchyMoments.ascendingChamber N := hs
    rw [Set.indicator_of_notMem hmi, Set.indicator_of_notMem hsi]

theorem lintegral_increasing_eq_ascending (s : ℂ) (N : ℕ) :
    (∫⁻ x in increasingChamber N, ENNReal.ofReal (eigenvalueWeight s N x)) =
      ∫⁻ x in CauchyMoments.ascendingChamber N,
        ENNReal.ofReal (eigenvalueWeight s N x) := by
  rw [← lintegral_indicator (measurableSet_increasingChamber N),
    ← lintegral_indicator (CauchyMoments.measurableSet_ascendingChamber N)]
  apply lintegral_congr
  intro x
  have he := congrFun (increasing_indicator_eq_ascending_indicator s N) x
  have he' := congrArg ENNReal.ofReal he
  classical
  by_cases hw : x ∈ increasingChamber N <;>
    by_cases ha : x ∈ CauchyMoments.ascendingChamber N <;>
      simp only [Set.indicator, hw, ha, ite_true, ite_false, ENNReal.ofReal_zero] at he' ⊢ <;>
        exact he'

theorem lintegral_eigenvalueWeight_eq_factorial_mul_increasing (s : ℂ) (N : ℕ) :
    (∫⁻ x : Fin N → ℝ, ENNReal.ofReal (eigenvalueWeight s N x)) =
      (N.factorial : ℝ≥0∞) *
        ∫⁻ x in increasingChamber N, ENNReal.ofReal (eigenvalueWeight s N x) := by
  rw [lintegral_increasing_eq_ascending]
  apply CauchyMoments.lintegral_symmetric_eq_factorial_mul_ascendingChamber
  · intro σ x
    rw [eigenvalueWeight_comp_perm]
  · intro x hx
    rw [eigenvalueWeight_zero_of_not_injective s N x hx, ENNReal.ofReal_zero]

theorem integral_eigenvalueWeight_eq_factorial_mul_increasing (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) :
    (∫ x : Fin N → ℝ, eigenvalueWeight s N x) =
      (N.factorial : ℝ) * ∫ x in increasingChamber N, eigenvalueWeight s N x := by
  have hi := integrable_eigenvalueWeight s N hs
  have hc := hi.restrict (s := increasingChamber N)
  have hn : ∀ᵐ x ∂(volume : Measure (Fin N → ℝ)), 0 ≤ eigenvalueWeight s N x :=
    Filter.Eventually.of_forall (eigenvalueWeight_nonneg s N)
  have hnc : ∀ᵐ x ∂volume.restrict (increasingChamber N), 0 ≤ eigenvalueWeight s N x :=
    Filter.Eventually.of_forall (eigenvalueWeight_nonneg s N)
  have he := lintegral_eigenvalueWeight_eq_factorial_mul_increasing s N
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,
    ← ofReal_integral_eq_lintegral_ofReal hc hnc] at he
  have ht := congrArg ENNReal.toReal he
  simpa only [ENNReal.toReal_ofReal (integral_nonneg (eigenvalueWeight_nonneg s N)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] using ht

/-- The actual finite integral of equation (5)'s body on its weak chamber. -/
noncomputable def orderedNormalizer (s : ℂ) (N : ℕ)
    (_hs : (-1 / 2 : ℝ) < s.re) : ℝ :=
  ∫ x in increasingChamber N, eigenvalueWeight s N x

theorem orderedNormalizer_eq_div (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    orderedNormalizer s N hs =
      (∫ x : Fin N → ℝ, eigenvalueWeight s N x) / (N.factorial : ℝ) := by
  rw [integral_eigenvalueWeight_eq_factorial_mul_increasing s N hs]
  have hf : (N.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero N
  simp only [orderedNormalizer, mul_div_cancel_left₀ _ hf]

theorem orderedNormalizer_pos (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    0 < orderedNormalizer s N hs := by
  rw [orderedNormalizer_eq_div]
  exact div_pos (integral_eigenvalueWeight_pos s N hs) (by positivity)

/-- Equation (5)'s normalized density relative to weak-chamber Lebesgue measure. -/
noncomputable def orderedDensity (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) (x : Fin N → ℝ) : ℝ :=
  eigenvalueWeight s N x / orderedNormalizer s N hs

theorem orderedDensity_nonneg (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re)
    (x : Fin N → ℝ) : 0 ≤ orderedDensity s N hs x :=
  div_nonneg (eigenvalueWeight_nonneg s N x) (orderedNormalizer_pos s N hs).le

theorem continuous_orderedDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Continuous (orderedDensity s N hs) :=
  (continuous_eigenvalueWeight s N).div_const _

theorem measurable_orderedDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Measurable (orderedDensity s N hs) :=
  (continuous_orderedDensity s N hs).measurable

theorem integrable_orderedDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Integrable (orderedDensity s N hs) (volume.restrict (increasingChamber N)) :=
  ((integrable_eigenvalueWeight s N hs).restrict).div_const _

theorem integral_orderedDensity (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    (∫ x in increasingChamber N, orderedDensity s N hs x) = 1 := by
  simp only [orderedDensity, integral_div]
  change orderedNormalizer s N hs / orderedNormalizer s N hs = 1
  exact div_self (orderedNormalizer_pos s N hs).ne'

/-- The independently defined finite-dimensional law in equation (5). -/
noncomputable def orderedMeasure (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    Measure (Fin N → ℝ) :=
  (volume.restrict (increasingChamber N)).withDensity
    (fun x => ENNReal.ofReal (orderedDensity s N hs x))

theorem orderedMeasure_univ (s : ℂ) (N : ℕ) (hs : (-1 / 2 : ℝ) < s.re) :
    orderedMeasure s N hs Set.univ = 1 := by
  rw [orderedMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_orderedDensity s N hs)
      (Filter.Eventually.of_forall (orderedDensity_nonneg s N hs)),
    integral_orderedDensity, ENNReal.ofReal_one]

instance orderedMeasure_isProbabilityMeasure (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) : IsProbabilityMeasure (orderedMeasure s N hs) where
  measure_univ := orderedMeasure_univ s N hs

theorem orderedMeasure_compl_increasingChamber (s : ℂ) (N : ℕ)
    (hs : (-1 / 2 : ℝ) < s.re) :
    orderedMeasure s N hs (increasingChamber N)ᶜ = 0 := by
  rw [orderedMeasure,
    withDensity_apply _ (measurableSet_increasingChamber N).compl,
    Measure.restrict_restrict (measurableSet_increasingChamber N).compl,
    Set.compl_inter_self, Measure.restrict_empty, lintegral_zero_measure]

end MatrixBougerol.HuaPickrellOrdered
