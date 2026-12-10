import ISDE.Approximation.OrderedDensities
import ISDE.Approximation.SplineRows
import ISDE.Intertwiners.OrbitalLinks
import Mathlib.Data.Nat.Choose.Basic

/-! Translate Olshanski's consecutive-window density (56) to the
derivative density (58) on the strict chamber. The density comparison
is almost everywhere, so the point values of splines at knots are immaterial. -/

open Filter MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace ISDE.Approximation

open OrbitalBeta.Draft

def finiteKnots {N : ℕ} (b : Fin N → ℝ) (j : ℕ) : ℝ :=
  if hj : j < N then b ⟨j, hj⟩ else 0

theorem injOn_finiteKnots {N : ℕ} {b : Fin N → ℝ} (hb : StrictAnti b) :
    Set.InjOn (finiteKnots b) (Set.Iio N) := by
  intro i hi j hj he
  simp only [finiteKnots, dite_eq_left (Set.mem_Iio.mp hi), dite_eq_left (Set.mem_Iio.mp hj)] at he
  exact congrArg Fin.val (hb.injective he)

/-- The rank-`K` consecutive-window determinant in (56). A distant pair
has zero-based indices `l, n+i` with `l<i`. The product over these
pairs is grouped according to the right endpoint. -/
noncomputable def orderedWindowSplineWeight {n K : ℕ} (b : Fin (n+K) → ℝ)
    (y : Fin K → ℝ) : ℝ :=
  (∏ i : Fin K, ((n+i.val).choose i.val : ℝ) /
    ∏ l ∈ Finset.range i.val, (finiteKnots b l - finiteKnots b (n+i.val))) *
  (Matrix.of (fun (i j : Fin K) => splineWindow (finiteKnots b) n i.val 0 (y j))).det *
  descendingVandermonde y

/-- The scalar splines in the rows of (58), each on a prefix of the upper row. -/
noncomputable def prefixSplineDensities {n K : ℕ} (b : Fin (n+K) → ℝ)
    (i : Fin K) : ℝ → ℝ :=
  splineWindow (finiteKnots b) n 0 i.val

/-- Olshanski, arXiv:1302.7116v1, Theorem 3.3, expressed for the already
constructed Dixon–Anderson corners and descending rows. This measure
hypothesis includes (57) by taking the bottom level. -/
def FiniteOrderedWindowSplineIdentity : Prop :=
  ∀ (k n : ℕ) (_ : 0 < n) (b : Row (n+(k+1))) (_ : StrictAnti b.val),
    ((ISDE.finiteDACorner k (n+k) (Nat.le_add_left k n) b).map (fun y => y.val) =
      (volume.restrict (descendingChamber (k+1))).withDensity
        (fun y => ENNReal.ofReal (orderedWindowSplineWeight (n := n) b.val y))) ∧
    (∀ᵐ y ∂volume.restrict (descendingChamber (k+1)), 0 ≤ orderedWindowSplineWeight (n := n) b.val y)

/-- Away from the knot hyperplanes the two real densities in (56) and
(58) agree. The inverse factorials cancel the corresponding part of
the descending factorials in the derivative matrix. -/
theorem orderedSplineWeight_prefix_eq_window {n K : ℕ} (hn : 0 < n)
    {b : Fin (n+K) → ℝ} (hb : StrictAnti b) (y : Fin K → ℝ)
    (hy : ∀ j i, y j ≠ b i) :
    orderedSplineWeight (prefixSplineDensities (n := n) b) y = orderedWindowSplineWeight (n := n) b y := by
  let Δ := descendingVandermonde y
  have hknots (j : Fin K) (i : ℕ) (hi : i < n+K) : y j ≠ finiteKnots b i := by
    simpa only [finiteKnots, dite_eq_left hi] using hy j ⟨i, hi⟩
  change
    (∏ i : Fin K, (i.val.factorial : ℝ)⁻¹) *
      (Matrix.of (fun (i j : Fin K) =>
        iteratedDeriv i.val (splineWindow (finiteKnots b) n 0 i.val) (y j))).det * Δ = _
  rw [det_iteratedDeriv_splineWindows _ hn (injOn_finiteKnots hb) y hknots, ← mul_assoc]
  have hfactor (i : Fin K) :
      (i.val.factorial : ℝ)⁻¹ * (((n+i.val).descFactorial i.val : ℝ) /
        ∏ l ∈ Finset.range i.val, (finiteKnots b l - finiteKnots b (n+i.val))) =
      ((n+i.val).choose i.val : ℝ) /
        ∏ l ∈ Finset.range i.val, (finiteKnots b l - finiteKnots b (n+i.val)) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← mul_div_assoc, ← mul_assoc,
      inv_mul_cancel₀, one_mul]
    exact_mod_cast Nat.factorial_ne_zero i.val
  rw [← Finset.prod_mul_distrib]
  simp_rw [hfactor]
  rfl

private theorem ae_avoids_finiteKnots {n K : ℕ} (b : Fin (n+K) → ℝ) :
    ∀ᵐ y : Fin K → ℝ ∂volume, ∀ j i, y j ≠ b i := by
  apply Filter.eventually_all.mpr
  intro j
  apply Filter.eventually_all.mpr
  intro i
  rw [ae_iff, volume_pi]
  simpa only [Set.preimage, Set.mem_singleton_iff, Function.eval, not_not] using
    Measure.pi_eval_preimage_null (fun _ : Fin K => (volume : Measure ℝ))
      (i := j) (measure_singleton (b i))

/-- The ordinary ordered derivative density (58) follows from (56) by
the checked triangular row expansion, for every distinct upper row. -/
theorem finiteDACorner_ordered_derivative_density
    (h : FiniteOrderedWindowSplineIdentity)
    (k n : ℕ) (hn : 0 < n) (b : Row (n+(k+1))) (hb : StrictAnti b.val) :
    (ISDE.finiteDACorner k (n+k) (Nat.le_add_left k n) b).map (fun y => y.val) =
      (volume.restrict (descendingChamber (k+1))).withDensity
        (fun y => ENNReal.ofReal (orderedSplineWeight (prefixSplineDensities (n := n) b.val) y)) := by
  rw [(h k n hn b hb).1]
  apply withDensity_congr_ae
  apply ae_restrict_of_ae
  filter_upwards [ae_avoids_finiteKnots (n := n) b.val] with y hy
  rw [orderedSplineWeight_prefix_eq_window hn hb y hy]

/-- The real derivative density inherits its sign from the ordered
window density, first on the chamber and then on all labels. -/
theorem ae_nonneg_orderedSplineWeight_prefix
    (h : FiniteOrderedWindowSplineIdentity)
    (k n : ℕ) (hn : 0 < n) (b : Row (n+(k+1))) (hb : StrictAnti b.val) :
    0 ≤ᵐ[volume] orderedSplineWeight (prefixSplineDensities (n := n) b.val) := by
  apply ae_of_ae_restrict_descending
  · intro σ y
    change (0 : ℝ) ≤ _ ↔ (0 : ℝ) ≤ _
    rw [orderedSplineWeight_comp_perm]
  · filter_upwards [(h k n hn b hb).2, ae_restrict_of_ae (ae_avoids_finiteKnots (n := n) b.val)]
      with y hnonneg hy
    exact (orderedSplineWeight_prefix_eq_window hn hb y hy).symm ▸ hnonneg

private theorem orderedWindowSplineWeight_rankOne {n : ℕ} (b : Fin (n+1) → ℝ) (y : Fin 1 → ℝ) :
    orderedWindowSplineWeight (n := n) b y = explicitSpline Finset.univ b (y 0) := by
  have hv : descendingVandermonde y = 1 := by simp [descendingVandermonde_eq_product]
  rw [orderedWindowSplineWeight, Matrix.det_fin_one, hv, mul_one]
  simp only [Matrix.of_apply, Fin.prod_univ_one, Fin.val_zero, Nat.add_zero, Nat.choose_zero_right,
    Nat.cast_one, Finset.range_zero, Finset.prod_empty, div_one, one_mul]
  unfold splineWindow
  have hS : Finset.Ico 0 (0+n+0+1) = Finset.univ.map (Fin.valEmbedding : Fin (n+1) ↪ ℕ) := by
    ext j
    simp [Nat.Ico_zero_eq_range]
  rw [hS, explicitSpline_map]
  have hb : finiteKnots b ∘ (Fin.valEmbedding : Fin (n+1) ↪ ℕ) = b := by
    funext i
    simp only [Function.comp_apply, Fin.valEmbedding_apply, finiteKnots, dite_eq_left i.isLt]
  rw [hb]

/-- The scalar case of the Olshanski input, giving (57) in the exact
rank-one kernel and the nonnegativity of the spline density. -/
theorem rankOneSpline_of_finiteOrderedWindowSplineIdentity (h : FiniteOrderedWindowSplineIdentity)
    (n : ℕ) (hn : 0 < n) (b : Row (n+1)) (hb : StrictAnti b.val) :
    rankOneSpline b.val = volume.withDensity (fun z => ENNReal.ofReal (explicitSpline Finset.univ b.val z)) ∧
      0 ≤ᵐ[volume] explicitSpline Finset.univ b.val := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) := by
    rw [volume_pi]
    exact measurePreserving_funUnique volume (Fin 1)
  have hu : descendingChamber 1 = Set.univ := by
    ext y
    simp only [descendingChamber, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro i j _
    rw [Subsingleton.elim i j]
  obtain ⟨hμ, hpos⟩ := h 0 n hn b hb
  simp only [hu, Measure.restrict_univ, orderedWindowSplineWeight_rankOne] at hμ hpos
  change (ISDE.finiteDACorner 0 n (Nat.zero_le n) b).map (fun y : Row 1 => y.val) =
    volume.withDensity (fun y : Fin 1 → ℝ => ENNReal.ofReal (explicitSpline Finset.univ b.val (e y))) at hμ
  constructor
  · rw [← ISDE.finiteDACorner_bottom]
    change (ISDE.finiteDACorner 0 n (Nat.zero_le n) b).map (e ∘ fun y => y.val) = _
    rw [← Measure.map_map e.measurable
      (show Measurable (fun y : Row 1 => y.val) from measurable_subtype_coe), hμ]
    ext S hS
    rw [Measure.map_apply e.measurable hS, withDensity_apply _ (e.measurable hS), withDensity_apply _ hS]
    exact he.setLIntegral_comp_preimage_emb e.measurableEmbedding
      (fun z : ℝ => ENNReal.ofReal (explicitSpline Finset.univ b.val z)) S
  · change ∀ᵐ z : ℝ ∂volume, 0 ≤ explicitSpline Finset.univ b.val z
    rw [← he.map_eq]
    exact e.measurableEmbedding.ae_map_iff.mpr hpos

end ISDE.Approximation
