import ISDE.Approximation.WeakDeterminant
import ISDE.Intertwiners.PositiveLinks
import OrbitalBeta.Foundations.DixonAndersonDensity

/-! The adjacent density (36) in the decreasing convention of
arXiv:2408.00717v2, with the same factorial and Vandermonde. -/

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace ISDE

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations Approximation
open LaguerreGeneral LaguerreGeneral.Internal MatrixBougerol

private theorem vandermondeFactor_reverse {K : ℕ} (x : Fin K → ℝ) :
    vandermondeFactor K (reverseCoordinates x) = descendingVandermonde x := by
  let F (q : Fin K × Fin K) := if q.1 < q.2 then x q.2.rev - x q.1.rev else 1
  let G (q : Fin K × Fin K) := if q.1 < q.2 then x q.1 - x q.2 else 1
  let e := (Equiv.prodComm (Fin K) (Fin K)).trans (Equiv.prodCongr Fin.revPerm Fin.revPerm)
  have h (q : Fin K × Fin K) : F (e q) = G q := by
    simp [e, F, G, Fin.rev_lt_rev]
  calc
    vandermondeFactor K (reverseCoordinates x) = ∏ q, F q := by
      rw [Fintype.prod_prod_type, vandermondeFactor]
      simp_rw [Finset.prod_filter]
      rfl
    _ = ∏ q, F (e q) := (Equiv.prod_comp e F).symm
    _ = ∏ q, G q := Finset.prod_congr rfl fun q _ => h q
    _ = descendingVandermonde x := by
      rw [Fintype.prod_prod_type, descendingVandermonde_eq_product]
      have hI (i : Fin K) : Ioi i = univ.filter (fun j => i < j) := by ext; simp
      simp_rw [hI, Finset.prod_filter]
      rfl

private theorem dixonAndersonDensityExpr_one {K : ℕ}
    (x : Fin (K+1) → ℝ) (y : Fin K → ℝ) :
    dixonAndersonDensityExpr K 1 x y =
      (K.factorial : ℝ) * vandermondeFactor K y / vandermondeFactor (K+1) x := by
  unfold dixonAndersonDensityExpr
  norm_num [Real.Gamma_one, Real.rpow_zero, Real.rpow_neg_one]
  rw [Real.Gamma_nat_eq_factorial]
  change (K.factorial : ℝ) * (vandermondeFactor (K+1) x)⁻¹ * vandermondeFactor K y = _
  rw [div_eq_mul_inv]
  ring

theorem decreasingDixonAndersonDensity_thetaOne {K : ℕ} (b : Row (K+1)) (y : Fin K → ℝ) :
    decreasingDixonAndersonDensity 1 b y =
      (K.factorial : ℝ) * descendingVandermonde y / descendingVandermonde b.val := by
  unfold decreasingDixonAndersonDensity
  exact (dixonAndersonDensityExpr_one (reverseCoordinates b.val) (reverseCoordinates y)).trans
    (congrArg₂ (fun s t => (K.factorial : ℝ) * s / t)
      (vandermondeFactor_reverse y) (vandermondeFactor_reverse b.val))

/-- The exact density on strictly ordered input rows, including the
indicator via restriction to the adjacent interlacing region. -/
theorem dixonAnderson_thetaOne_adjacent_density (n : ℕ)
    (b : Row (n+2)) (hb : StrictAnti b.val) :
    (dixonAnderson (.finite thetaOne) n b).map (Subtype.val : Row (n+1) → Fin (n+1) → ℝ) =
      (volume.restrict (decreasingInterlacingRegion b)).withDensity
        (fun y => ENNReal.ofReal (((n+1).factorial : ℝ) *
          descendingVandermonde y / descendingVandermonde b.val)) := by
  rw [dixonAnderson_coordinates_density_strict n thetaOne b hb]
  exact congrArg (fun f => (volume.restrict (decreasingInterlacingRegion b)).withDensity f)
    (funext fun y => congrArg ENNReal.ofReal (decreasingDixonAndersonDensity_thetaOne b y))

/-- The positive restriction uses the same adjacent density on the same
interlacing region, which is already nonnegative for this input row. -/
theorem positiveDALink_adjacent_density (n : ℕ)
    (b : WFin (n+2)) (hb : StrictAnti b.val) :
    (positiveDALink n b).map (Subtype.val : WFin (n+1) → Fin (n+1) → ℝ) =
      (volume.restrict (decreasingInterlacingRegion (orbitalRow b))).withDensity
        (fun y => ENNReal.ofReal (((n+1).factorial : ℝ) *
          descendingVandermonde y / descendingVandermonde b.val)) := by
  change (positiveDALink n b).map ((Subtype.val : Row (n+1) → Fin (n+1) → ℝ) ∘ orbitalRow) = _
  let f : Row (n+1) → Fin (n+1) → ℝ := Subtype.val
  have hf : Measurable f := measurable_subtype_coe
  calc
    _ = ((positiveDALink n b).map orbitalRow).map f :=
      (Measure.map_map hf continuous_orbitalRow.measurable).symm
    _ = (dixonAnderson (.finite thetaOne) n (orbitalRow b)).map f :=
      congrArg (Measure.map f) (map_positiveDALink n b)
    _ = _ := dixonAnderson_thetaOne_adjacent_density n (orbitalRow b) hb

end ISDE
