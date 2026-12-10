module

public import LaguerreGeneral.Internal.ResidueElementary
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- The characteristic-polynomial covariance as an explicit omitted-root sum. -/
noncomputable def nodalCovariance {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (m : ℕ) (z t : R) : R :=
  ∑ i ∈ s, x i ^ m * Polynomial.eval z (Lagrange.nodal (s.erase i) x) *
    Polynomial.eval t (Lagrange.nodal (s.erase i) x)

lemma eval_nodal_factor {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (z : R) (i : ι) (hi : i ∈ s) :
    Polynomial.eval z (Lagrange.nodal s x) =
      (z - x i) * Polynomial.eval z (Lagrange.nodal (s.erase i) x) := by
  rw [Lagrange.nodal_eq_mul_nodal_erase hi]
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

/-- The first-power characteristic covariance has an exact Bezout numerator.
No distinct-root or auxiliary-parameter restriction is needed. -/
lemma nodalCovariance_one_bezout {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (z t : R) :
    (z - t) * nodalCovariance s x 1 z t =
      t * Polynomial.eval t (Polynomial.derivative (Lagrange.nodal s x)) *
          Polynomial.eval z (Lagrange.nodal s x) -
        z * Polynomial.eval z (Polynomial.derivative (Lagrange.nodal s x)) *
          Polynomial.eval t (Lagrange.nodal s x) := by
  simp only [nodalCovariance, pow_one, Lagrange.derivative_nodal, Polynomial.eval_finsetSum,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_nodal_factor s x z i hi, eval_nodal_factor s x t i hi]
  ring

/-- The second-power covariance retains the exact root-count term. -/
lemma nodalCovariance_two_bezout {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (z t : R) :
    (z - t) * nodalCovariance s x 2 z t =
      t ^ 2 * Polynomial.eval t (Polynomial.derivative (Lagrange.nodal s x)) *
          Polynomial.eval z (Lagrange.nodal s x) -
        z ^ 2 * Polynomial.eval z (Polynomial.derivative (Lagrange.nodal s x)) *
          Polynomial.eval t (Lagrange.nodal s x) +
        (s.card : R) * (z - t) * Polynomial.eval z (Lagrange.nodal s x) *
          Polynomial.eval t (Lagrange.nodal s x) := by
  have hcard : (s.card : R) * (z - t) * Polynomial.eval z (Lagrange.nodal s x) *
      Polynomial.eval t (Lagrange.nodal s x) =
      ∑ i ∈ s, (z - t) * Polynomial.eval z (Lagrange.nodal s x) *
        Polynomial.eval t (Lagrange.nodal s x) := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hcard]
  simp only [nodalCovariance, Lagrange.derivative_nodal, Polynomial.eval_finsetSum,
    Finset.mul_sum, Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  rw [eval_nodal_factor s x z i hi, eval_nodal_factor s x t i hi]
  ring

end LaguerreGeneral.Internal
