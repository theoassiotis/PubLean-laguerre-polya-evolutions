import ISDE.Approximation.OrbitalUniformApprox
import ISDE.Approximation.OrderedDensities
import ISDE.Intertwiners.OrbitalContinuity

/-! Remove the Gaussian regularization in (63)–(64) of
arXiv:2408.00717v2 from the ordinary density proved in
`ISDE.Approximation.GaussianBoundaryDensity`. -/

open Filter MeasureTheory
open scoped BoundedContinuousFunction CompactlySupported ContDiff ENNReal Topology

namespace ISDE.Approximation

open OrbitalBeta.Draft OrbitalBeta.Foundations

/-- Increase the last O–V coordinate by the nonnegative regularizing
variance, keeping the particles and first trace fixed. -/
noncomputable def gaussianRegularize (w : Omega) (ε : ℝ) : Omega :=
  { w with gamma2 := w.gamma2 + max ε 0
           gamma2_nonneg := add_nonneg w.gamma2_nonneg (le_max_right _ _) }

@[simp] theorem gaussianRegularize_zero (w : Omega) : gaussianRegularize w 0 = w := by
  exact @omega_ext (gaussianRegularize w 0) w rfl rfl rfl
    (by simp [gaussianRegularize])

theorem gaussianRegularize_delta (w : Omega) (ε : ℝ) (hε : 0 ≤ ε) :
    (gaussianRegularize w ε).delta = w.delta + ε := by
  simp [Omega.delta, gaussianRegularize, max_eq_left hε]
  ring

theorem continuous_gaussianRegularize (w : Omega) : Continuous (gaussianRegularize w) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun ε => (w.alphaPlus, w.alphaMinus, w.gamma1,
    (w.gamma2 + max ε 0) + (∑' k, (w.alphaPlus k)^2) + ∑' k, (w.alphaMinus k)^2))
  fun_prop

/-- Proposition 2.38 for a positive Gaussian regularization. The scalar
density is that of the actual bottom law. The ordered density is that of
the actual kth boundary link in the same chart. -/
def GaussianBoundaryOrderedSplineIdentity : Prop :=
  ∀ (k : ℕ) (w : Omega) (ε : ℝ), 0 < ε →
    ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ Integrable p ∧ (∀ x, 0 ≤ p x) ∧
      finiteDiagonalLaw thetaOne (gaussianRegularize w ε) =
        volume.withDensity (fun x => ENNReal.ofReal (p x)) ∧
      (∀ᵐ y ∂volume, 0 ≤ orderedSplineWeight (fun _ : Fin (k+1) => p) y) ∧
      (boundaryDACorner k (gaussianRegularize w ε)).map Subtype.val =
        (volume.restrict (descendingChamber (k+1))).withDensity
          (fun y => ENNReal.ofReal (orderedSplineWeight (fun _ => p) y))

/-- The weak form of (63) follows from the smooth density and the weak
continuity in (64). Both limits use the actual kernels. -/
theorem boundaryDACornerSplineIdentity_of_gaussian
    (h : GaussianBoundaryOrderedSplineIdentity) : BoundaryDACornerSplineIdentity := by
  intro k w g hg hs
  let ε (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
  have ht : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let a (n : ℕ) := gaussianRegularize w (ε n)
  have ha : Tendsto a atTop (𝓝 w) := by
    simpa only [Function.comp_def, gaussianRegularize_zero] using
      ((continuous_gaussianRegularize w).tendsto 0).comp ht
  have hK := ((continuous_symmetrizeRowMeasure (k+1)).comp (continuous_boundaryDACorner k)).tendsto w
  let φ := (⟨⟨g, hg.continuous⟩, hs⟩ : C_c((Fin (k+1) → ℝ), ℝ)).toBoundedContinuousFunction
  have hl := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (hK.comp ha) φ
  have hscalar (i : Fin (k+1)) :
      Tendsto (fun n => (fun _ : Fin (k+1) => (finiteDiagonalLaw thetaOne (a n)).toProbabilityMeasure) i)
        atTop (𝓝 ((fun _ : Fin (k+1) => (finiteDiagonalLaw thetaOne w).toProbabilityMeasure) i)) :=
    ((continuous_finiteDiagonalLaw thetaOne).tendsto w).comp ha
  have hr := tendsto_weakSplineDeterminant_of_scalar_laws hscalar (vandermondeTest hg hs)
    (HasCompactSupport.mul_left (f := descendingVandermonde) hs)
  apply tendsto_nhds_unique hl
  refine hr.congr fun n => ?_
  obtain ⟨p, hp, hi, hpos, hscalar, hweight, hμ⟩ := h k w (ε n) (hε n)
  change weakSplineDeterminant (fun _ => finiteDiagonalLaw thetaOne (a n))
    (vandermondeTest hg hs) = ∫ y, g y ∂symmetrizeRowMeasure (boundaryDACorner k (a n))
  rw [show finiteDiagonalLaw thetaOne (a n) = volume.withDensity (fun x => ENNReal.ofReal (p x)) from hscalar]
  exact (integral_symmetrize_of_orderedSmoothDensity (boundaryDACorner k (a n)) (fun _ => p)
    (fun _ => hp) (fun _ => hi) (fun _ => hpos) hweight hμ hg hs).symm

end ISDE.Approximation
