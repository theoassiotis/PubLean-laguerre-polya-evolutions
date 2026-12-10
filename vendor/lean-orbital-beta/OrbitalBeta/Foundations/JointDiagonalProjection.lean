module

public import OrbitalBeta.Boundary.JointDiagonalCharacteristic

/-! Exact projection of joint diagonals and the imaginary-axis transform
identity. Observable identities hold on EVERY finite prefix, without an
interlacing or probability hypothesis. Only the measure identity invokes the
actual finite orbital projection. The limiting analytic input remains explicit. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta.Foundations
open Draft

/-- Extend an arbitrary finite prefix by zero rows. No interlacing is asserted. -/
def prefixCompletion (N : ℕ) (p : OrbitalPrefix (N+1)) : Draft.Array :=
  fun n => if h : n < N+1 then prefixRows (N+1) p ⟨n,h⟩ else constantRow (n+1) 0

theorem arrayPrefix_prefixCompletion (N : ℕ) (p : OrbitalPrefix (N+1)) :
    arrayPrefix N (prefixCompletion N p) = p := by
  apply (orbitalPrefixEquivRows (N+1)).injective
  change prefixRows (N+1) (arrayPrefix N (prefixCompletion N p)) = prefixRows (N+1) p
  funext i
  rw [arrayPrefix_row]
  simp only [prefixCompletion, dite_eq_left i.isLt]

theorem arrayPrefix_surjective (N : ℕ) : Function.Surjective (arrayPrefix N) :=
  fun p => ⟨prefixCompletion N p, arrayPrefix_prefixCompletion N p⟩

/-- Truncation preserves every retained trace-difference diagonal. This is an
identity of observables on arbitrary finite products of weak rows. -/
theorem prefixDiagonal_prefixProjection (k N : ℕ) (h : k ≤ N)
    (i : Fin (k+1)) (p : OrbitalPrefix (N+1)) :
    prefixDiagonal k i (prefixProjection k N h p) =
      prefixDiagonal N (Fin.castLE (Nat.succ_le_succ h) i) p := by
  obtain ⟨a, rfl⟩ := arrayPrefix_surjective N p
  rw [prefixProjection_arrayPrefix, prefixDiagonal_arrayPrefix, prefixDiagonal_arrayPrefix]
  rfl

theorem prefixDiagonalVector_prefixProjection (k N : ℕ) (h : k ≤ N)
    (p : OrbitalPrefix (N+1)) :
    prefixDiagonalVector k (prefixProjection k N h p) =
      fun i => prefixDiagonal N (Fin.castLE (Nat.succ_le_succ h) i) p := by
  funext i
  exact prefixDiagonal_prefixProjection k N h i p

/-- At every valid source rank, orbitalPrefixAt is literally the pushforward
of the actual fixed-top finite orbital law by the prefix projection. -/
theorem orbitalPrefixAt_eq_map_projection (t : PositiveTheta) (a : Draft.Array)
    (k N : ℕ) (h : k ≤ N) :
    (orbitalPrefixAt (.finite t) a k N : Measure (OrbitalPrefix (k+1))) =
      (orbitalBetaPrefix (.finite t) N (a N)).map (prefixProjection k N h) := by
  rw [orbitalPrefixAt, dite_eq_left h, Measure.coe_toProbabilityMeasure,
    finiteOrbitalProjection, Kernel.map_apply _ (measurable_prefixProjection k N h)]
  rfl

/-- The existing actual joint Laplace transform on the imaginary axis equals
exactly the actual projected-prefix Fourier transform. No symmetry,
independence, interlacing, or Bessel representation is assumed for observables. -/
theorem finiteJointDiagonalLaplace_imaginary_eq_orbitalPrefixJointFourier
    (t : PositiveTheta) (a : Draft.Array) (k N : ℕ) (h : k ≤ N)
    (z : Fin (k+1) → ℝ) :
    finiteJointDiagonalLaplace t N (k+1) (a N) (Nat.succ_le_succ h)
      (fun i => Complex.I * (z i : ℂ)) = orbitalPrefixJointFourier t a k N z := by
  have hc : Continuous (fun p : OrbitalPrefix (k+1) =>
      Complex.exp ((∑ i, (z i : ℂ) * (prefixDiagonal k i p : ℂ)) * Complex.I)) := by
    apply Complex.continuous_exp.comp
    apply Continuous.mul_const
    apply continuous_finsetSum
    intro i _
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_prefixDiagonal k i))
  rw [orbitalPrefixJointFourier_eq_integral, orbitalPrefixAt_eq_map_projection t a k N h,
    integral_map (measurable_prefixProjection k N h).aemeasurable hc.aestronglyMeasurable]
  unfold finiteJointDiagonalLaplace
  apply integral_congr_ae
  exact ae_of_all _ fun p => by
    dsimp only [finiteJointDiagonalIntegrand, Function.comp_apply]
    congr 1
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [prefixDiagonal_prefixProjection]
    ring

end OrbitalBeta.Foundations

namespace OrbitalBeta
open Draft Foundations

/-- The imaginary-axis limit of the ACTUAL finite joint Laplace transforms.
The harmless source-rank shift makes all k+1 coordinate projections valid.
This is an explicit analytic obligation, not a theorem asserted globally. -/
def OrbitalJointLaplaceImaginaryLimit (t : PositiveTheta) : Prop :=
  ∀ (a : Draft.Array) (ω : Omega), OVLimit a ω → ∀ (k : ℕ) (z : Fin (k+1) → ℝ),
    Tendsto (fun n => finiteJointDiagonalLaplace t (n+k) (k+1) (a (n+k))
      (Nat.succ_le_succ (Nat.le_add_left k n)) (fun i => Complex.I * (z i : ℂ))) atTop
        (𝓝 (∏ i, characteristic ω (.finite t) (z i)))

/-- Exact identification of the two actual-transform analytic formulations;
only a finite source-rank shift separates their indexing conventions. -/
theorem orbitalJointFourierLimit_iff_laplaceImaginary (t : PositiveTheta) :
    OrbitalJointFourierLimit t ↔ OrbitalJointLaplaceImaginaryLimit t := by
  constructor
  · intro h a ω hω k z
    have hshift := (tendsto_add_atTop_iff_nat k).mpr (h a ω hω k z)
    exact hshift.congr' (Filter.Eventually.of_forall fun n =>
      (finiteJointDiagonalLaplace_imaginary_eq_orbitalPrefixJointFourier
        t a k (n+k) (Nat.le_add_left k n) z).symm)
  · intro h a ω hω k z
    apply (tendsto_add_atTop_iff_nat k).mp
    exact (h a ω hω k z).congr' (Filter.Eventually.of_forall fun n =>
      finiteJointDiagonalLaplace_imaginary_eq_orbitalPrefixJointFourier
        t a k (n+k) (Nat.le_add_left k n) z)

/-- Actual finite Laplace convergence on the imaginary axis supplies the
joint weak-limit obligation. No Bessel or independence assumption is hidden. -/
theorem orbitalJointDiagonalLimit_of_laplaceImaginary (t : PositiveTheta)
    (h : OrbitalJointLaplaceImaginaryLimit t) : OrbitalJointDiagonalLimit t :=
  orbitalJointDiagonalLimit_of_fourier t ((orbitalJointFourierLimit_iff_laplaceImaginary t).mpr h)

theorem orbitalJointDiagonalLimit_iff_laplaceImaginary (t : PositiveTheta) :
    OrbitalJointDiagonalLimit t ↔ OrbitalJointLaplaceImaginaryLimit t :=
  (orbitalJointDiagonalLimit_iff_fourier t).trans (orbitalJointFourierLimit_iff_laplaceImaginary t)

end OrbitalBeta
