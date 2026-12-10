module

public import InterlacingDiffusions.Analysis.BoxDeterminantIntegral
public import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

 

@[expose] public section

noncomputable section

open Set MeasureTheory
open scoped BigOperators

namespace InterlacingDiffusions

theorem measurableSet_strictChamber (n : ℕ) : MeasurableSet (strictChamber n) := by
  simp only [strictChamber, StrictMono, ofPred_forall]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
    MeasurableSet.iInter fun _ => measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)

theorem mem_fibre_iff {n : ℕ} {x : Fin (n + 1) → ℝ} {y : Fin n → ℝ} :
    y ∈ fibre x ↔ unequalInterlaces x y := by
  simp only [fibre, Set.mem_Icc, Pi.le_def, unequalInterlaces, forall_and]

theorem lower_le_upper {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x) :
    lower x ≤ upper x := by
  intro i
  exact hx (by simp [Fin.le_iff_val_le_val])

theorem monotone_of_mem_fibre {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : Monotone x)
    {y : Fin n → ℝ} (hy : y ∈ fibre x) : Monotone y := by
  intro i j hij
  rcases eq_or_lt_of_le hij with h | h
  · exact le_of_eq (congrArg y h)
  · exact (hy.2 i).trans ((hx (show i.succ ≤ j.castSucc by
      change i.val + 1 ≤ j.val
      have hij' : i.val < j.val := h
      omega)).trans (hy.1 j))

theorem vandermonde_eq_prod {n : ℕ} (x : Fin n → ℝ) :
    vandermonde x = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (x j - x i) :=
  Matrix.det_vandermonde x

theorem vandermonde_nonneg {n : ℕ} {x : Fin n → ℝ} (hx : Monotone x) :
    0 ≤ vandermonde x := by
  rw [vandermonde_eq_prod]
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j hj =>
    sub_nonneg.mpr (hx (Finset.mem_Ioi.mp hj).le)

theorem vandermonde_pos {n : ℕ} {x : Fin n → ℝ} (hx : StrictMono x) :
    0 < vandermonde x := by
  rw [vandermonde_eq_prod]
  exact Finset.prod_pos fun i _ => Finset.prod_pos fun j hj =>
    sub_pos.mpr (hx (Finset.mem_Ioi.mp hj))

theorem isCompact_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) : IsCompact (fibre x) :=
  isCompact_Icc

theorem measurableSet_fibre {n : ℕ} (x : Fin (n + 1) → ℝ) : MeasurableSet (fibre x) :=
  measurableSet_Icc

theorem brownianDensity_nonneg {n : ℕ} {x : Fin (n + 1) → ℝ} (hx : StrictMono x)
    {y : Fin n → ℝ} (hy : y ∈ fibre x) : 0 ≤ brownianDensity x y := by
  exact div_nonneg (mul_nonneg (by positivity)
    (vandermonde_nonneg (monotone_of_mem_fibre hx.monotone hy))) (vandermonde_pos hx).le

end InterlacingDiffusions
