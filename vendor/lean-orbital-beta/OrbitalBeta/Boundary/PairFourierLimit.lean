module

public import OrbitalBeta.Foundations.FirstLastPairFourier
public import OrbitalBeta.Foundations.FiniteTraceStabilityLimit
public import OrbitalBeta.Boundary.PairJointDiagonalReduction

/-! The actual pair Fourier limit follows from one-step characteristic
stability and scalar O-V convergence. Exchangeability then gives every joint
rank through the previously checked infinite-sequence reduction. -/
@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
namespace OrbitalBeta
open Draft Foundations

/-- Two actual finite orbital diagonals asymptotically factor along every
O-V sequence. All quantitative and scalar inputs are proved internally. -/
theorem tendsto_lastTwoDiagonalFourier_of_ovLimit (t : PositiveTheta)
    {a : Draft.Array} {ω : Omega} (hω : OVLimit a ω) (s u : ℝ) :
    Tendsto (fun n => lastTwoDiagonalFourier t n (a (n+1)) s u) atTop
      (𝓝 (characteristic ω (.finite t) s * characteristic ω (.finite t) u)) := by
  have hs := (tendsto_finiteTraceCharacteristic_of_ovLimit t hω s).comp (tendsto_add_atTop_nat 1)
  have hu := (tendsto_finiteTraceCharacteristic_of_ovLimit t hω u).comp (tendsto_add_atTop_nat 1)
  have he : Tendsto (fun n => lastTwoDiagonalFourier t n (a (n+1)) s u -
      finiteTraceCharacteristic t (a (n+1)) s * finiteTraceCharacteristic t (a (n+1)) u)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _)
      (fun n => (norm_lastTwoDiagonalFourier_sub_product_le t n (a (n+1)) s u).trans
        (integral_norm_finiteTraceCharacteristic_sub_dixonAnderson_le t n (a (n+1)) s))
    simpa only [mul_zero] using (tendsto_finiteTraceStabilityScale_of_ovLimit t hω).const_mul |s|
  simpa only [Function.comp_apply, zero_add, sub_add_cancel] using he.add (hs.mul hu)



theorem orbitalPairFourierLimit (t : PositiveTheta) : OrbitalPairFourierLimit t := by
  intro a ω hω z
  apply (tendsto_add_atTop_iff_nat 1).mp
  have h := tendsto_lastTwoDiagonalFourier_of_ovLimit t hω (z 1) (z 0)
  simp only [Fin.prod_univ_two] at ⊢
  rw [mul_comm (characteristic ω (.finite t) (z 0))]
  exact h.congr' (Filter.Eventually.of_forall fun n =>
    (orbitalPrefixJointFourier_pair_eq_lastTwo t a n z).symm)

/-- Every finite joint orbital diagonal transform converges to the actual
product characteristic function. This supplies the former Fourier input. -/
theorem orbitalJointFourierLimit (t : PositiveTheta) : OrbitalJointFourierLimit t :=
  orbitalJointFourierLimit_of_pairFourier t (orbitalPairFourierLimit t)

/-- Actual weak convergence of every finite joint diagonal vector. -/
theorem orbitalJointDiagonalLimit (t : PositiveTheta) : OrbitalJointDiagonalLimit t :=
  orbitalJointDiagonalLimit_of_pairFourier t (orbitalPairFourierLimit t)

end OrbitalBeta
