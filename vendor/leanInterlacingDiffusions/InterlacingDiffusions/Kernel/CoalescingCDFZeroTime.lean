module

public import InterlacingDiffusions.Kernel.CoalescingCDFCollision
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic

/-! The literal zero-time corrected CDF determinant on ordered states and
ordered thresholds is the actual joint right-inclusive threshold indicator.
This is finite determinant algebra, not a coalescing transition-law claim. -/

@[expose] public section
noncomputable section
open Set Matrix
open scoped BigOperators
namespace InterlacingDiffusions

/-- Zero-time right-inclusive scalar CDF. -/
def zeroTimeCDF (x y : ℝ) : ℝ := if x ≤ y then 1 else 0

/-- Every permutation sends some column at most i to a row at least i. This
is the exact finite pigeonhole used by the vanishing rectangular corner. -/
lemma exists_perm_column_le_row_ge {n : ℕ} (σ : Equiv.Perm (Fin n)) (i : Fin n) :
    ∃ j : Fin n, j ≤ i ∧ i ≤ σ j := by
  classical
  by_contra! hn
  have hs : (Finset.Iic i).image σ ⊆ Finset.Iio i := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Iio.mpr (hn k (Finset.mem_Iic.mp hk))
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ σ.injective,Fin.card_Iic,Fin.card_Iio] at hc
  omega

/-- A lower-left zero corner containing a diagonal position forces the entire
square determinant to vanish; the corner dimensions sum to n+1. -/
lemma det_eq_zero_of_lower_corner {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (hzero : ∀ r c, i ≤ r → c ≤ i → M r c = 0) : M.det = 0 := by
  classical
  rw [Matrix.det_apply']
  apply Finset.sum_eq_zero
  intro σ _
  obtain ⟨j,hji,hij⟩ := exists_perm_column_le_row_ge σ i
  have hp : ∏ k : Fin n, M (σ k) k = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ j) (hzero (σ j) j hij hji)
  rw [hp,mul_zero]

lemma coalescingCDFDet_zeroTime_eq_one_of_thresholds {n : ℕ}
    (z v : Fin n → ℝ) (hv : Monotone v) (hdiag : ∀ i, z i ≤ v i) :
    coalescingCDFDet zeroTimeCDF z v = 1 := by
  classical
  have htri : (coalescingCDFMatrix zeroTimeCDF z v).IsLowerTriangular := by
    intro i j hij
    change i < j at hij
    have hle := (hdiag i).trans (hv hij.le)
    simp only [coalescingCDFMatrix,zeroTimeCDF,hle,ite_true,hij,sub_self]
  rw [coalescingCDFDet,Matrix.det_of_isLowerTriangular _ htri]
  simp only [coalescingCDFMatrix,zeroTimeCDF,hdiag,ite_true,lt_self_iff_false,ite_false,sub_zero,
    Finset.prod_const_one]

lemma coalescingCDFDet_zeroTime_eq_zero_of_threshold_failure {n : ℕ}
    (z v : Fin n → ℝ) (hz : Monotone z) (hv : Monotone v)
    (hbad : ¬ ∀ i, z i ≤ v i) : coalescingCDFDet zeroTimeCDF z v = 0 := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp hbad
  apply det_eq_zero_of_lower_corner _ i
  intro r c hir hci
  have hfalse : ¬ z r ≤ v c := by
    have hzr := hz hir
    have hvc := hv hci
    exact fun h => hi (hzr.trans (h.trans hvc))
  have hrc : ¬ r < c := not_lt_of_ge (hci.trans hir)
  simp only [coalescingCDFMatrix,zeroTimeCDF,hfalse,ite_false,hrc,sub_self]

/-- Literal terminal recovery of the corrected CDF determinant: ordered free
terminal states give precisely the actual joint threshold indicator. -/
lemma coalescingCDFDet_zeroTime_eq_indicator {n : ℕ}
    (z v : Fin n → ℝ) (hz : Monotone z) (hv : Monotone v) :
    coalescingCDFDet zeroTimeCDF z v = if ∀ i, z i ≤ v i then 1 else 0 := by
  classical
  split_ifs with hh
  · exact coalescingCDFDet_zeroTime_eq_one_of_thresholds z v hv hh
  · exact coalescingCDFDet_zeroTime_eq_zero_of_threshold_failure z v hz hv hh

lemma coalescingCDFDet_zeroTime_nonneg {n : ℕ}
    (z v : Fin n → ℝ) (hz : Monotone z) (hv : Monotone v) :
    0 ≤ coalescingCDFDet zeroTimeCDF z v := by
  rw [coalescingCDFDet_zeroTime_eq_indicator z v hz hv]
  split_ifs <;> norm_num

lemma coalescingCDFDet_zeroTime_le_one {n : ℕ}
    (z v : Fin n → ℝ) (hz : Monotone z) (hv : Monotone v) :
    coalescingCDFDet zeroTimeCDF z v ≤ 1 := by
  rw [coalescingCDFDet_zeroTime_eq_indicator z v hz hv]
  split_ifs <;> norm_num

end InterlacingDiffusions
