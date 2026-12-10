module

public import OrbitalBeta.Foundations.FiniteDiagonalLaw
public import OrbitalBeta.Boundary.ExtremalOrbitalLimit



@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
namespace OrbitalBeta.Foundations
open Draft

def prefixDiagonalVector (k : ℕ) (p : OrbitalPrefix (k+1)) : Fin (k+1) → ℝ :=
  fun i => prefixDiagonal k i p

theorem continuous_prefixDiagonalVector (k : ℕ) : Continuous (prefixDiagonalVector k) :=
  continuous_pi fun i => continuous_prefixDiagonal k i

theorem measurable_prefixDiagonalVector (k : ℕ) : Measurable (prefixDiagonalVector k) :=
  (continuous_prefixDiagonalVector k).measurable

theorem prefixDiagonalVector_arrayPrefix (k : ℕ) (a : Draft.Array) :
    prefixDiagonalVector k (arrayPrefix k a) = fun i => diagonal a i.val := by
  funext i
  exact prefixDiagonal_arrayPrefix k i a

def prefixJointDiagonalLaw (M : Draft.Law) (k : ℕ) : ProbabilityMeasure (Fin (k+1) → ℝ) :=
  (arrayPrefixLaw M k).map (prefixDiagonalVector k)

theorem prefixJointDiagonalLaw_eq_map (M : Draft.Law) (k : ℕ) :
    (prefixJointDiagonalLaw M k : Measure (Fin (k+1) → ℝ)) =
      Measure.map (fun a : Draft.Array => fun i : Fin (k+1) => diagonal a i.val)
        (M : Measure Draft.Array) := by
  rw [prefixJointDiagonalLaw, ProbabilityMeasure.toMeasure_map]
  change Measure.map (prefixDiagonalVector k)
    (Measure.map (arrayPrefix k) (M : Measure Draft.Array)) = _
  rw [Measure.map_map (measurable_prefixDiagonalVector k) (measurable_arrayPrefix k)]
  congr 1
  funext a
  exact prefixDiagonalVector_arrayPrefix k a

end OrbitalBeta.Foundations
