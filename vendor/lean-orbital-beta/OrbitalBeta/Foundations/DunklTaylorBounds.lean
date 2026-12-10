module

public import OrbitalBeta.Foundations.DunklEulerBound
public import OrbitalBeta.Foundations.DunklHomogeneousTaylor

/-! Coupling-independent coefficient majorants for polynomial Dunkl Taylor
terms. The spectral size uses the sum of absolute coordinate values. -/
@[expose] public section
noncomputable section
open MvPolynomial
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def spectralSize (a : σ → ℝ) : ℝ := ∑ i : σ, |a i|

omit [DecidableEq σ] in
theorem spectralSize_nonneg (a : σ → ℝ) : 0 ≤ spectralSize a :=
  Finset.sum_nonneg fun i _ => abs_nonneg (a i)

omit [DecidableEq σ] in
@[simp] theorem spectralSize_zero : spectralSize (fun _ : σ => (0 : ℝ)) = 0 := by
  simp [spectralSize]

omit [Fintype σ] in
theorem abs_coeff_X_mul_le (q : MvPolynomial σ ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hq : ∀ d, |q.coeff d| ≤ B) (i : σ) (d : σ →₀ ℕ) :
    |(X i*q).coeff d| ≤ B := by
  rw [coeff_X_mul']
  split_ifs
  · exact hq _
  · simpa only [abs_zero] using hB

/-- Multiplication by the actual spectral linear polynomial increases a
uniform absolute coefficient bound by at most the spectral l¹ size. -/
theorem abs_coeff_spectralLinear_mul_le (a : σ → ℝ) (q : MvPolynomial σ ℝ)
    (B : ℝ) (hB : 0 ≤ B) (hq : ∀ d, |q.coeff d| ≤ B) (d : σ →₀ ℕ) :
    |(((∑ i : σ, C (a i)*X i)*q).coeff d)| ≤ spectralSize a*B := by
  rw [Finset.sum_mul, coeff_sum]
  calc
    |∑ i : σ, ((C (a i)*X i)*q).coeff d| ≤
        ∑ i : σ, |((C (a i)*X i)*q).coeff d| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : σ, |a i| * B := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_assoc, coeff_C_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_coeff_X_mul_le q B hB hq i d) (abs_nonneg _)
    _ = spectralSize a*B := by rw [← Finset.sum_mul]; rfl

/-- The algebraic homogeneous Euler recurrence gives the factorial
coefficient majorant. The actual constructed Taylor terms will supply
all recurrence inputs below. -/
theorem abs_coeff_le_factorial_of_dunklEuler_recurrence
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (q : ℕ → MvPolynomial σ ℝ)
    (hzero : q 0 = 1) (hhom : ∀ n, (q n).IsHomogeneous n)
    (hrec : ∀ n, dunklEulerSum κ (q (n+1)) = (∑ i : σ, C (a i)*X i)*q n)
    (n : ℕ) : ∀ d, |(q n).coeff d| ≤ spectralSize a^n/(n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro d
    rw [hzero]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    rw [coeff_one]
    split_ifs <;> norm_num
  | succ n ih =>
    intro d
    have hB : 0 ≤ spectralSize a^n/(n.factorial : ℝ) := by
      exact div_nonneg (pow_nonneg (spectralSize_nonneg a) _) (by positivity)
    have hb := abs_coeff_le_div_of_dunklEulerSum_eq κ hκ (n+1) (Nat.succ_pos n)
      (q (n+1)) ((∑ i : σ, C (a i)*X i)*q n) (hhom (n+1)) (hrec n)
      (spectralSize a*(spectralSize a^n/(n.factorial : ℝ)))
      (mul_nonneg (spectralSize_nonneg a) hB)
      (abs_coeff_spectralLinear_mul_le a (q n) _ hB ih) d
    calc
      |(q (n+1)).coeff d| ≤
          (spectralSize a*(spectralSize a^n/(n.factorial : ℝ)))/((n+1 : ℕ) : ℝ) := hb
      _ = spectralSize a^(n+1)/((n+1).factorial : ℝ) := by
        simp only [Nat.factorial_succ, Nat.cast_mul, pow_succ, div_eq_mul_inv, mul_inv_rev]
        ring

/-- Every coefficient of the actual uniquely constructed homogeneous
Dunkl Taylor term has the coupling-independent factorial majorant. All
Euler and homogeneous recurrence inputs are supplied by its construction. -/
theorem abs_coeff_dunklHomogeneousTaylor_le
    (κ : ℝ) (hκ : 0 ≤ κ) (a : σ → ℝ) (n : ℕ) (d : σ →₀ ℕ) :
    |(dunklHomogeneousTaylor κ hκ a n).coeff d| ≤
      spectralSize a^n/(n.factorial : ℝ) :=
  abs_coeff_le_factorial_of_dunklEuler_recurrence κ hκ a
    (dunklHomogeneousTaylor κ hκ a)
    (dunklHomogeneousTaylor_zero κ hκ a)
    (dunklHomogeneousTaylor_isHomogeneous κ hκ a)
    (dunklHomogeneousTaylor_euler κ hκ a) n d

end OrbitalBeta.Foundations
