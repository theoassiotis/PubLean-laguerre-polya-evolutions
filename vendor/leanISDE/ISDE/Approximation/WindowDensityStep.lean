import ISDE.Approximation.WindowFiber
import ISDE.Approximation.WindowNormalization

/-! The real density calculation in the decreasing-rank step of (56).
The kernel-composition proof applies this identity after canceling the
Vandermonde of the higher row. -/

open MeasureTheory
open scoped BigOperators

namespace ISDE.Approximation

/-- The spline determinant with its scalar prefactor, before multiplying by
the Vandermonde of the observation row. -/
noncomputable def normalizedWindowDeterminant (b : ℕ → ℝ) (n K : ℕ) (x : Fin K → ℝ) : ℝ :=
  windowNormalizer b n K *
    (Matrix.of (fun (i j : Fin K) => splineWindow b n i.val 0 (x j))).det

theorem orderedWindowSplineWeight_eq_normalizedDeterminant {n K : ℕ}
    (b : Fin (n+K) → ℝ) (x : Fin K → ℝ) :
    orderedWindowSplineWeight (n := n) b x =
      normalizedWindowDeterminant (finiteKnots b) n K x * descendingVandermonde x := rfl

theorem measurable_normalizedWindowDeterminant (b : ℕ → ℝ) (n K : ℕ) :
    Measurable (normalizedWindowDeterminant b n K) := by
  unfold normalizedWindowDeterminant
  apply measurable_const.mul
  have h (i : Fin K) : Measurable (splineWindow b n i.val 0) := by
    unfold splineWindow
    simpa only [iteratedDeriv_zero] using
      measurable_iteratedDeriv_explicitSpline (Finset.Ico i.val (i.val+n+0+1)) b 0 (Nat.zero_le _)
  simp only [Matrix.det_apply', Matrix.of_apply]
  exact Finset.measurable_fun_sum _ fun σ _ => measurable_const.mul <|
    Finset.measurable_fun_prod _ fun j _ => (h (σ j)).comp (measurable_pi_apply j)

theorem integrable_normalizedWindowDeterminant {b : ℕ → ℝ} {n K : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Set.Iio (n+K))) :
    Integrable (normalizedWindowDeterminant b n K) :=
  (integrable_windowDeterminant hn hb).const_mul _

/-- The adjacent factorial and the integral on the box above the lower
row exactly give the next normalized determinant in (56). -/
theorem normalizedWindowDeterminant_rankStep {b : ℕ → ℝ} {n k : ℕ} (hn : 0 < n)
    (hb : Set.InjOn b (Set.Iio (n+(k+2)))) {y : Fin (k+1) → ℝ} (hy : Antitone y) :
    ((k+1).factorial : ℝ) *
      (∫ x : Fin (k+2) → ℝ in {x | ∀ i : Fin (k+1), x i.succ ≤ y i ∧ y i ≤ x i.castSucc},
        normalizedWindowDeterminant b n (k+2) x) =
      normalizedWindowDeterminant b (n+1) (k+1) y := by
  have hgap (i : Fin (k+1)) : b i.val ≠ b (n+i.val+1) := by
    intro hab
    have hi := i.isLt
    have he := hb (Set.mem_Iio.mpr (by omega)) (Set.mem_Iio.mpr (by omega)) hab
    omega
  unfold normalizedWindowDeterminant
  rw [integral_const_mul, integral_windowDeterminant_interlacing hn hb hy]
  rw [← mul_assoc, mul_comm ((k+1).factorial : ℝ), ← mul_assoc,
    windowNormalizer_rankStep b n (k+1) hgap]

end ISDE.Approximation
