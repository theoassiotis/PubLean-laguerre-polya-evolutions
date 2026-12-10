module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring

/-! An actual exponential envelope for the elementary simplex product in the
Bessel product formula. No product formula, density normalization, probability
measure or asymptotic statement is assumed or constructed here. -/
@[expose] public section
noncomputable section
open scoped BigOperators
namespace OrbitalBeta.Foundations
variable {σ : Type*} [Fintype σ]

/-- The actual simplex factor `(1-sum z/y) * product (1+z_i/u_i)`. -/
def simplexProductFactor (y : ℝ) (u z : σ → ℝ) : ℝ :=
  (1-(∑ i, z i)/y) * ∏ i, (1+z i/u i)

@[simp] theorem simplexProductFactor_zero (y : ℝ) (u : σ → ℝ) :
    simplexProductFactor y u (0 : σ → ℝ) = 1 := by
  simp [simplexProductFactor]

/-- Nonnegativity on the closed simplex, including its vanishing boundary. -/
theorem simplexProductFactor_nonneg (y : ℝ) (u z : σ → ℝ)
    (hy : 0 < y) (hu : ∀ i, 0 < u i) (hz : ∀ i, 0 ≤ z i)
    (hs : (∑ i, z i) ≤ y) : 0 ≤ simplexProductFactor y u z := by
  apply mul_nonneg
  · exact sub_nonneg.mpr ((div_le_one hy).mpr hs)
  · exact Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg (hz i) (hu i).le)

/-- The explicit decay coefficient is strictly positive when `0<y<l`. -/
theorem simplexProduct_decayRate_pos {y l : ℝ} (hy : 0 < y) (hyl : y < l) :
    0 < 1/y-1/l := by
  exact sub_pos.mpr ((one_div_lt_one_div (hy.trans hyl) hy).mpr hyl)

/-- Global exponential envelope for the actual factor. It holds at the
closed-simplex boundary without logarithms and for an empty index type. -/
theorem simplexProductFactor_le_exp (y l : ℝ) (u z : σ → ℝ)
    (hy : 0 < y) (hyl : y < l) (hu : ∀ i, l ≤ u i)
    (hz : ∀ i, 0 ≤ z i) :
    simplexProductFactor y u z ≤
      Real.exp (-(1/y-1/l)*(∑ i, z i)) := by
  have hl : 0 < l := hy.trans hyl
  have hui (i : σ) : 0 < u i := hl.trans_le (hu i)
  have hfirst : 1-(∑ i, z i)/y ≤ Real.exp (-(∑ i, z i)/y) := by
    have h := Real.add_one_le_exp (-(∑ i, z i)/y)
    simpa only [neg_div, sub_eq_add_neg, add_comm] using h
  have hprod0 : 0 ≤ ∏ i, (1+z i/u i) :=
    Finset.prod_nonneg fun i _ => add_nonneg zero_le_one (div_nonneg (hz i) (hui i).le)
  have hprod : (∏ i, (1+z i/u i)) ≤ ∏ i, Real.exp (z i/u i) := by
    apply Finset.prod_le_prod₀
    · intro i _
      exact add_nonneg zero_le_one (div_nonneg (hz i) (hui i).le)
    · intro i _
      simpa only [add_comm] using Real.add_one_le_exp (z i/u i)
  have hsum : (∑ i, z i/u i) ≤ (∑ i, z i)/l := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun i _ => div_le_div_of_nonneg_left (hz i) hl (hu i)
  calc
    simplexProductFactor y u z ≤
        Real.exp (-(∑ i, z i)/y) * ∏ i, Real.exp (z i/u i) :=
      mul_le_mul hfirst hprod hprod0 (Real.exp_pos _).le
    _ = Real.exp (-(∑ i, z i)/y + ∑ i, z i/u i) := by
      rw [← Real.exp_sum, Real.exp_add]
    _ ≤ Real.exp (-(∑ i, z i)/y + (∑ i, z i)/l) :=
      Real.exp_le_exp.mpr (add_le_add le_rfl hsum)
    _ = _ := by congr 1; ring

/-- Both signs of the envelope, on the full closed simplex. -/
theorem simplexProductFactor_bounds (y l : ℝ) (u z : σ → ℝ)
    (hy : 0 < y) (hyl : y < l) (hu : ∀ i, l ≤ u i)
    (hz : ∀ i, 0 ≤ z i) (hs : (∑ i, z i) ≤ y) :
    0 ≤ simplexProductFactor y u z ∧ simplexProductFactor y u z ≤
      Real.exp (-(1/y-1/l)*(∑ i, z i)) :=
  ⟨simplexProductFactor_nonneg y u z hy (fun i => (hy.trans hyl).trans_le (hu i)) hz hs,
    simplexProductFactor_le_exp y l u z hy hyl hu hz⟩

/-- The factor is at most one on the simplex. -/
theorem simplexProductFactor_le_one (y l : ℝ) (u z : σ → ℝ)
    (hy : 0 < y) (hyl : y < l) (hu : ∀ i, l ≤ u i)
    (hz : ∀ i, 0 ≤ z i) :
    simplexProductFactor y u z ≤ 1 := by
  apply (simplexProductFactor_le_exp y l u z hy hyl hu hz).trans
  rw [Real.exp_le_one_iff]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (simplexProduct_decayRate_pos hy hyl).le)
    (Finset.sum_nonneg fun i _ => hz i)

/-- Away from the zero vertex the factor is strictly less than one. -/
theorem simplexProductFactor_lt_one (y l : ℝ) (u z : σ → ℝ)
    (hy : 0 < y) (hyl : y < l) (hu : ∀ i, l ≤ u i)
    (hz : ∀ i, 0 ≤ z i) (hspos : 0 < ∑ i, z i) :
    simplexProductFactor y u z < 1 := by
  apply (simplexProductFactor_le_exp y l u z hy hyl hu hz).trans_lt
  rw [Real.exp_lt_one_iff]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (simplexProduct_decayRate_pos hy hyl)) hspos

end OrbitalBeta.Foundations
