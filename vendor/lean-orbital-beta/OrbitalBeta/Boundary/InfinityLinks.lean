module

public import OrbitalBeta.Boundary.DixonAnderson
public import OrbitalBeta.Foundations.InfinityAlgebra

/-! The actual theta=infinity links are deterministic normalized differentiation,
with all roots counted with multiplicity. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace OrbitalBeta
open Draft Foundations

def uniformSimplex {N : ℕ} (hN : 0 < N) : positiveWeightSimplex N :=
  ⟨fun _ => 1 / (N:ℝ), (fun _ => uniformWeights_pos hN), uniformWeights_sum hN⟩

theorem weightSimplexLaw_infinity {N : ℕ} (hN : 0 < N) :
    (weightSimplexLaw hN .infinity : Measure (positiveWeightSimplex N)) =
      Measure.dirac (uniformSimplex hN) := by
  apply (MeasurableEmbedding.subtype_coe
    (measurableSet_positiveWeightSimplex N)).map_injective
  rw [weightSimplexLaw_map, Measure.map_dirac' measurable_subtype_coe]
  rfl

/-- Ordered roots of the normalized derivative, constructed from the equal-weight
weighted-root map. The lower row may be empty and coordinates may coincide. -/
def derivativeRow (N : ℕ) (b : Row (N+1)) : Row N :=
  weightedRoot N (weightedRootExistence N) (b, uniformSimplex (Nat.succ_pos N))

theorem derivativeRow_interlaces (N : ℕ) (b : Row (N+1)) :
    Interlaces (derivativeRow N b) b :=
  weightedRoot_interlaces N (weightedRootExistence N) _

theorem continuous_derivativeRow (N : ℕ) : Continuous (derivativeRow N) :=
  (continuous_weightedRoot N (weightedRootExistence N)).comp
    (continuous_id.prodMk continuous_const)

theorem rowPolynomial_derivativeRow (N : ℕ) (b : Row (N+1)) :
    rowPolynomial (derivativeRow N b) =
      Polynomial.C (1 / ((N+1:ℕ):ℝ)) * (rowPolynomial b).derivative := by
  have hc := weightedRoot_coefficients N (weightedRootExistence N)
    (b, uniformSimplex (Nat.succ_pos N))
  have hp : rowPolynomial (derivativeRow N b) =
      deletionPolynomial b (fun _ => 1 / ((N+1:ℕ):ℝ)) :=
    Polynomial.ext fun k => congrFun hc k
  exact hp.trans (deletionPolynomial_uniform_eq_derivative b)

theorem weightedRootKernel_infinity (N : ℕ) (b : Row (N+1)) :
    weightedRootKernel N (weightedRootExistence N) .infinity b =
      Measure.dirac (derivativeRow N b) := by
  have hm : Measurable (fun w : positiveWeightSimplex (N+1) =>
      weightedRoot N (weightedRootExistence N) (b,w)) :=
    (measurable_weightedRoot N (weightedRootExistence N)).comp
      (measurable_const.prodMk measurable_id)
  rw [weightedRootKernel, samplingKernel_apply, weightSimplexLaw_infinity,
    Measure.map_dirac' hm]
  rfl

 
theorem dixonAnderson_infinity (n : ℕ) (b : Row (n+2)) :
    dixonAnderson .infinity n b = Measure.dirac (derivativeRow (n+1) b) :=
  weightedRootKernel_infinity (n+1) b

theorem derivativeRow_eq_iff (N : ℕ) (b : Row (N+1)) (a : Row N) :
    derivativeRow N b = a ↔ rowPolynomial a =
      Polynomial.C (1 / ((N+1:ℕ):ℝ)) * (rowPolynomial b).derivative := by
  constructor
  · intro h
    rw [← h]
    exact rowPolynomial_derivativeRow N b
  · intro h
    apply rowPolynomial_injective N
    exact (rowPolynomial_derivativeRow N b).trans h.symm

theorem derivativeRow_eq_of_sharedCoefficients (N : ℕ) (c : ℕ → ℝ)
    (b : Row (N+1)) (a : Row N)
    (hb : rowPolynomial b = infinityRowPolynomial c (N+1))
    (ha : rowPolynomial a = infinityRowPolynomial c N) : derivativeRow N b = a := by
  apply (derivativeRow_eq_iff N b a).mpr
  rw [hb, normalized_derivative_infinityRowPolynomial c (Nat.succ_pos N)]
  exact ha

theorem dixonAnderson_infinity_of_sharedCoefficients (n : ℕ) (c : ℕ → ℝ)
    (b : Row (n+2)) (a : Row (n+1))
    (hb : rowPolynomial b = infinityRowPolynomial c (n+2))
    (ha : rowPolynomial a = infinityRowPolynomial c (n+1)) :
    dixonAnderson .infinity n b = Measure.dirac a := by
  rw [dixonAnderson_infinity, derivativeRow_eq_of_sharedCoefficients (n+1) c b a hb ha]

end OrbitalBeta
