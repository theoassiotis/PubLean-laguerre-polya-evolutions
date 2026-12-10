module

public import OV.ReciprocalProducts

/-! # Transporting the Laguerre integrand through reciprocal reversal -/

@[expose] public section

open Matrix Finset

namespace OV.Orbital

/-- Reciprocal form of the Laguerre interlacing integrand. With
sigma=eta+N*theta+1, psi=2 it has the inverse-Laguerre one-body power. -/
noncomputable def reciprocalLaguerreWeight {N : ℕ} (σ θ ψ : ℝ)
    (x : Tuple N) (y : Fin (N + 1) → ℝ) : ℝ :=
  |(Matrix.vandermonde y).det| * (∏ j, (y j) ^ (-σ - (N : ℝ) * θ - 1)) *
    (∏ i, ∏ j, |x.x i - y j| ^ (θ - 1)) *
      Real.exp (-ψ * ∑ j, (y j)⁻¹)

theorem reciprocalLaguerreWeight_factorization {N : ℕ} (σ θ ψ : ℝ)
    (x : Tuple N) (hx0 : ∀ i, 0 < x.x i)
    (y : Fin (N + 1) → ℝ) (hy0 : ∀ j, 0 < y j) :
    (∏ j, ((y j) ^ 2)⁻¹) * reciprocalLaguerreWeight σ θ ψ x (reciprocalReverse y) =
      (∏ i, (x.x i) ^ (((N : ℝ) + 1) * (θ - 1))) *
        laguerreInterlacingWeight σ θ ψ (reciprocalTuple x hx0) y := by
  have hc := reciprocalReverse_cross_rpow (reciprocalReverse x.x) y
    (reciprocalReverse_pos x.x hx0) hy0 (θ - 1)
  rw [reciprocalReverse_involutive] at hc
  have hcx : (∏ i, reciprocalReverse x.x i ^ (-(↑(N + 1) : ℝ) * (θ - 1))) =
      ∏ i, (x.x i) ^ (((N : ℝ) + 1) * (θ - 1)) := by
    rw [reciprocalReverse_prod x.x (fun t => t ^ (-(↑(N + 1) : ℝ) * (θ - 1)))]
    apply Finset.prod_congr rfl
    intro i _
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    push_cast
    ring
  rw [hcx] at hc
  have hb : (∏ j, reciprocalReverse y j ^ (-σ - (N : ℝ) * θ - 1)) =
      ∏ j, (y j) ^ (σ + (N : ℝ) * θ + 1) := by
    rw [reciprocalReverse_prod y (fun t => t ^ (-σ - (N : ℝ) * θ - 1))]
    apply Finset.prod_congr rfl
    intro j _
    rw [← Real.rpow_neg_eq_inv_rpow]
    congr 1
    ring
  have he : (∑ j, (reciprocalReverse y j)⁻¹) = ∑ j, y j := by
    change (∑ j : Fin (N + 1), (y j.rev)⁻¹⁻¹) = _
    simp only [inv_inv]
    exact Equiv.sum_comp Fin.revPerm y
  have hp : (∏ j, ((y j) ^ 2)⁻¹) * (∏ j, (y j) ^ (σ + (N : ℝ) * θ + 1)) *
      (∏ j, (y j) ^ (-(N : ℝ) * (θ - 1))) / (∏ j, (y j) ^ N) =
        ∏ j, (y j) ^ (σ - 1) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    have hj : ((y j) ^ 2)⁻¹ = (y j) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg (hy0 j).le, Real.rpow_two]
    rw [hj, ← Real.rpow_add (hy0 j), ← Real.rpow_add (hy0 j),
      ← Real.rpow_natCast, ← Real.rpow_sub (hy0 j)]
    congr 1
    ring
  rw [reciprocalLaguerreWeight, abs_det_vandermonde_reciprocalReverse y hy0, hb, hc, he]
  unfold laguerreInterlacingWeight
  change _ = _ * (|(Matrix.vandermonde y).det| * (∏ j, (y j) ^ (σ - 1)) *
    (∏ i, ∏ j, |reciprocalReverse x.x i - y j| ^ (θ - 1)) * Real.exp (-ψ * ∑ j, y j))
  rw [← hp]
  simp only [Nat.add_sub_cancel]
  ring

end OV.Orbital
