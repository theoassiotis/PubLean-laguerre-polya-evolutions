module

public import LaguerreGeneral.Internal.CharacteristicBezout
public import LaguerreGeneral.Internal.FinitePairSums
import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
open Polynomial

namespace LaguerreGeneral.Internal

/-- Bilinear first-power characteristic numerator, before setting its two arguments equal. -/
noncomputable def firstBezoutBilinear {R : Type*} [CommRing R]
    (p q : Polynomial R) (z t : R) : R :=
  t * Polynomial.eval t p.derivative * Polynomial.eval z q -
    z * Polynomial.eval z p.derivative * Polynomial.eval t q

/-- Bilinear second-power numerator with its explicit root-count scalar. -/
noncomputable def secondBezoutBilinear {R : Type*} [CommRing R]
    (c : R) (p q : Polynomial R) (z t : R) : R :=
  t ^ 2 * Polynomial.eval t p.derivative * Polynomial.eval z q -
    z ^ 2 * Polynomial.eval z p.derivative * Polynomial.eval t q +
    c * (z - t) * Polynomial.eval z p * Polynomial.eval t q

lemma firstBezoutBilinear_nodal {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (z t : R) :
    firstBezoutBilinear (Lagrange.nodal s x) (Lagrange.nodal s x) z t =
      (z - t) * nodalCovariance s x 1 z t :=
  (nodalCovariance_one_bezout s x z t).symm

lemma secondBezoutBilinear_nodal {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (x : ι → R) (z t : R) :
    secondBezoutBilinear (s.card : R) (Lagrange.nodal s x) (Lagrange.nodal s x) z t =
      (z - t) * nodalCovariance s x 2 z t :=
  (nodalCovariance_two_bezout s x z t).symm

/-- Removing two different upper nodes exposes one common characteristic factor. -/
lemma firstBezoutBilinear_linear_factors {R : Type*} [CommRing R]
    (a b z t : R) (p : Polynomial R) :
    firstBezoutBilinear ((Polynomial.X - Polynomial.C b) * p)
        ((Polynomial.X - Polynomial.C a) * p) z t +
      firstBezoutBilinear ((Polynomial.X - Polynomial.C a) * p)
        ((Polynomial.X - Polynomial.C b) * p) z t =
    ((z - b) * (t - a) + (z - a) * (t - b)) * firstBezoutBilinear p p z t +
      (z - t) * (a + b) * Polynomial.eval z p * Polynomial.eval t p := by
  simp only [firstBezoutBilinear, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

/-- The quadratic cross term lowers the root count by one and retains the exact 2ab correction. -/
lemma secondBezoutBilinear_linear_factors {R : Type*} [CommRing R]
    (c a b z t : R) (p : Polynomial R) :
    secondBezoutBilinear c ((Polynomial.X - Polynomial.C b) * p)
        ((Polynomial.X - Polynomial.C a) * p) z t +
      secondBezoutBilinear c ((Polynomial.X - Polynomial.C a) * p)
        ((Polynomial.X - Polynomial.C b) * p) z t =
    ((z - b) * (t - a) + (z - a) * (t - b)) * secondBezoutBilinear (c - 1) p p z t +
      (z - t) * (2 * a * b) * Polynomial.eval z p * Polynomial.eval t p := by
  simp only [secondBezoutBilinear, Polynomial.derivative_mul, Polynomial.derivative_sub,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  ring

end LaguerreGeneral.Internal
