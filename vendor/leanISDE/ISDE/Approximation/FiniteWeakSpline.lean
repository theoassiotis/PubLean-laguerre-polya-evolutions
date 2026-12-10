import ISDE.Approximation.FiniteSplineDensities
import ISDE.Approximation.FiniteSplineLimits
import ISDE.Approximation.SplineIntegration

/-! For the finite formula in (60), pass from the derivative density
(58) to actual products of scalar spline laws, then take the weak limit
at repeated knots. -/

open Filter MeasureTheory
open scoped ContDiff ENNReal SchwartzMap

namespace ISDE.Approximation

open OrbitalBeta.Draft

private theorem prefixSplineDensities_eq_explicitSpline {n K : ℕ}
    (b : Fin (n+K) → ℝ) (i : Fin K) :
    prefixSplineDensities (n := n) b i = explicitSpline Finset.univ (splinePrefix b i) := by
  unfold prefixSplineDensities splineWindow
  have hS : Finset.Ico 0 (0+n+i.val+1) =
      Finset.univ.map (Fin.valEmbedding : Fin (n+i.val+1) ↪ ℕ) := by
    ext j
    simp [Nat.Ico_zero_eq_range]
  rw [hS, explicitSpline_map]
  congr 1
  funext j
  change finiteKnots b j.val = b ⟨j.val, _⟩
  unfold finiteKnots
  rw [dite_eq_left (by have hi := i.isLt; have hj := j.isLt; omega)]

private theorem rankOneSpline_prefix_density
    (h : FiniteOrderedWindowSplineIdentity) {K n : ℕ} (hn : 0 < n)
    (b : Fin (n+K) → ℝ) (hb : StrictAnti b) (i : Fin K) :
    rankOneSpline (splinePrefix b i) =
      volume.withDensity (fun z => ENNReal.ofReal (prefixSplineDensities (n := n) b i z)) ∧
      0 ≤ᵐ[volume] prefixSplineDensities (n := n) b i := by
  have hs : StrictAnti (splinePrefix b i) := fun _ _ hh => hb hh
  let a : Row (n+i.val+1) := ⟨splinePrefix b i, hs.antitone⟩
  rw [prefixSplineDensities_eq_explicitSpline]
  exact rankOneSpline_of_finiteOrderedWindowSplineIdentity h (n+i.val) (by omega) a hs

private theorem prefixSplineDeriv_by_parts {K n : ℕ} (hn : 0 < n)
    (b : Fin (n+K) → ℝ) (i : Fin K) (r : ℕ) (hr : r < i.val)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hs : HasCompactSupport f) :
    (∫ x, iteratedDeriv (r+1) (prefixSplineDensities (n := n) b i) x * f x) =
      -(∫ x, iteratedDeriv r (prefixSplineDensities (n := n) b i) x * deriv f x) := by
  let S : Finset (Fin (n+i.val+1)) := Finset.univ
  let b' := splinePrefix (n := n) b i
  have hcard : S.card = n+i.val+1 := by simp [S]
  have hf' : ContDiff ℝ ∞ (deriv f) :=
    ContDiff.deriv' (n := ∞) (by simpa using hf)
  rw [prefixSplineDensities_eq_explicitSpline,
    integral_iteratedDeriv_explicitSpline_mul S b' (r+1) (by omega) hf hs,
    integral_iteratedDeriv_explicitSpline_mul S b' r (by omega) hf' hs.deriv,
    ← iteratedDeriv_succ', pow_succ]
  ring

set_option maxHeartbeats 600000 in
/-- Equations (58)–(60) at strict upper rows follow from the
consecutive-window density of Theorem 2.35. -/
theorem strictFiniteDACornerSplineIdentity_of_window
    (h : FiniteOrderedWindowSplineIdentity) : StrictFiniteDACornerSplineIdentity := by
  intro k n hn b hb g hg hs
  let p := prefixSplineDensities (n := n) b.val
  have hcard (i : Fin (k+1)) :
      (Finset.univ : Finset (Fin (n+i.val+1))).card = n+i.val+1 := by simp
  have hp (i : Fin (k+1)) (r : ℕ) (hr : r ≤ i.val) :
      Measurable (iteratedDeriv r (p i)) := by
    change Measurable (iteratedDeriv r (prefixSplineDensities (n := n) b.val i))
    rw [prefixSplineDensities_eq_explicitSpline]
    exact measurable_iteratedDeriv_explicitSpline _ _ _ (by rw [hcard]; omega)
  have hI (i : Fin (k+1)) (r : ℕ) (hr : r ≤ i.val) :
      Integrable (iteratedDeriv r (p i)) := by
    have hinj : Function.Injective (splinePrefix (n := n) b.val i) :=
      (show StrictAnti (splinePrefix b.val i) from fun _ _ hj => hb hj).injective
    change Integrable (iteratedDeriv r (prefixSplineDensities (n := n) b.val i))
    rw [prefixSplineDensities_eq_explicitSpline]
    exact integrable_iteratedDeriv_explicitSpline _ _ _ hinj.injOn
      (by rw [hcard]; omega) (by rw [hcard]; omega)
  have hscalar (i : Fin (k+1)) := rankOneSpline_prefix_density h hn b.val hb i
  rw [integral_symmetrize_eq_weightedDeterminant
    (finiteDACorner k (n+k) (Nat.le_add_left k n) b) p
    (measurable_orderedSplineWeight p (fun i => hp i i.val le_rfl))
    (ae_nonneg_orderedSplineWeight_prefix h k n hn b hb)
    (finiteDACorner_ordered_derivative_density h k n hn b hb) hg hs]
  rw [integral_densityDeterminant_eq_weakSplineDeterminant_of_by_parts
    (fun i r => iteratedDeriv r (p i)) hI (fun i => hp i 0 (Nat.zero_le _))
    (fun i => by simpa only [iteratedDeriv_zero] using (hscalar i).2)
    (fun i r hr => prefixSplineDeriv_by_parts hn b.val i r hr)
    (vandermondeTest hg hs) (HasCompactSupport.mul_left (f := descendingVandermonde) hs)]
  simp only [iteratedDeriv_zero]
  congr 1
  funext i
  exact (hscalar i).1.symm

/-- Extend the finite weak identity to repeated knots using the exact
weak limits of the orbital and scalar laws. -/
theorem finiteDACornerSplineIdentity_of_window
    (h : FiniteOrderedWindowSplineIdentity) : FiniteDACornerSplineIdentity :=
  finiteDACornerSplineIdentity_of_strict (strictFiniteDACornerSplineIdentity_of_window h)

end ISDE.Approximation
