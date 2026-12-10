module

public import OrbitalBeta.Foundations.RowPolynomial



@[expose] public section
noncomputable section
open MeasureTheory
open scoped BigOperators NNReal
namespace OrbitalBeta.Foundations
open Draft

def positiveSpikeRow (n : ℕ) (c : ℝ) (s : ℝ≥0) : Row (n+1) :=
  ⟨fun i => if i = 0 then c+(s:ℝ) else c, by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      by_cases hj : j = 0
      · simp only [hj, ite_true, le_refl]
      · simp only [hj, ite_false, ite_true]
        exact le_add_of_nonneg_right s.property
    · have hj : j ≠ 0 := by
        intro h
        subst j
        exact hi (Fin.le_zero_iff.mp hij)
      simp only [hi,hj,ite_false,le_refl]⟩

@[simp] theorem positiveSpikeRow_zero (n : ℕ) (c : ℝ) (s : ℝ≥0) :
    (positiveSpikeRow n c s).val 0 = c+(s:ℝ) := by simp [positiveSpikeRow]

@[simp] theorem positiveSpikeRow_succ (n : ℕ) (c : ℝ) (s : ℝ≥0) (i : Fin n) :
    (positiveSpikeRow n c s).val i.succ = c := by simp [positiveSpikeRow, Fin.succ_ne_zero]

theorem continuous_positiveSpikeRow (n : ℕ) (c : ℝ) : Continuous (positiveSpikeRow n c) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro i
  by_cases hi : i = 0
  · simp only [hi, ite_true]
    exact continuous_const.add NNReal.continuous_coe
  · simp only [hi, ite_false]
    exact continuous_const

theorem rowSum_positiveSpikeRow (n : ℕ) (c : ℝ) (s : ℝ≥0) :
    rowSum (positiveSpikeRow n c s) = ((n+1:ℕ):ℝ)*c+(s:ℝ) := by
  unfold rowSum
  rw [Fin.sum_univ_succ]
  simp only [positiveSpikeRow_zero, positiveSpikeRow_succ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem rowPolynomial_positiveSpikeRow (n : ℕ) (c : ℝ) (s : ℝ≥0) :
    rowPolynomial (positiveSpikeRow n c s) =
      (Polynomial.X-Polynomial.C c)^n * (Polynomial.X-Polynomial.C (c+(s:ℝ))) := by
  unfold rowPolynomial
  rw [Fin.prod_univ_succ]
  simp only [positiveSpikeRow_zero, positiveSpikeRow_succ, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  exact mul_comm _ _

end OrbitalBeta.Foundations
