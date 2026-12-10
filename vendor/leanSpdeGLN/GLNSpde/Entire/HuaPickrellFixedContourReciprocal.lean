import GLNSpde.Stochastic.ContinuousMartingaleCoordinateReciprocal
import GLNSpde.Entire.HuaPickrellFixedContourMartingale
import GLNSpde.Entire.HuaPickrellReciprocalResidual

/-! The signed reciprocal change of variables in (70) for a bounded
continuous semimartingale model of the contour-extracted zero process. -/

noncomputable section
open Complex Filter MeasureTheory
open scoped NNReal Topology
namespace GLNSpde
open Draft

private theorem hpContourRoot_ne_zero {f : Entire} {roots : ZeroIndex → ℝ}
    (h : labelsSignedZeros f roots) (i : ZeroIndex) : roots i ≠ 0 := by
  cases i with
  | inl i => exact (h.2.1 i).ne
  | inr i => exact (h.2.2.2.1 i).ne'

/-- The real reciprocal Itô drift, including the correction from the
root's diagonal bracket density, is precisely the pre-excess drift (70). -/
theorem hpFixedContourRootDrift_reciprocal_eq_preExcess (s : ℂ) (i : ZeroIndex)
    (p : Path (LP (1/2))) (roots : Time → ZeroIndex → ℝ) (t : Time)
    (h : labelsSignedZeros (p t).val (roots t)) :
    -((roots t i)^2)⁻¹ * hpFixedContourRootDrift s (p t).val (roots t i) +
      2 * (roots t i)⁻¹ =
      hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath p t) i := by
  rw [hpJointPreExcessDrift_eq_jet_of_labels s i t h]
  let u := roots t i
  let y := signedParticle (signedCanonicalHomeomorph.symm (p t)) i
  have hy : y = u⁻¹ := signedParticle_eq_inv_labelsSignedZeros h i
  have hu : u ≠ 0 := hpContourRoot_ne_zero h i
  have hc : ((y : ℂ)⁻¹) = (u : ℂ) := by rw [hy, Complex.ofReal_inv, inv_inv]
  change -(u^2)⁻¹ * hpFixedContourRootDrift s (p t).val u + 2 * u⁻¹ =
    (-2) * s.re * y - 2 * (logDeriv (dslope (p t).val.val (y : ℂ)⁻¹) (y : ℂ)⁻¹).re
  rw [hc, hy]
  unfold hpFixedContourRootDrift
  field_simp [hu]
  ring

section ReciprocalWindow

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration Time (inferInstance : MeasurableSpace Ω)}
  {U : Time → Ω → ι → ℝ}

/-- Bounded stopped zero coordinates with the contour drift and the
diagonal rate 2uᵢ² give reciprocal local tests with the exact signed
pre-excess drift and diagonal rate 2uᵢ⁻². The multiplier χ can be the
indicator of the chosen active window. -/
theorem hpFixedContourReciprocal_martingaleVersions (s : ℂ)
    (D : BoundedContinuousSemimartingale F P U)
    (hUa : StronglyAdapted F U) (hUc : ∀ p, Continuous (fun t => U t p))
    (hDa : ∀ k, StronglyAdapted F (fun t p => ∫ q in (0 : ℝ)..(t : ℝ), D.drift k q p))
    (p : Ω → Path (LP (1/2))) (roots : Ω → Time → ZeroIndex → ℝ) (label : ι → ZeroIndex)
    (χ : ℝ → Ω → ℝ) (δ R : ℝ) (hδ : 0 < δ)
    (hRange : ∀ᵐ ω ∂P, ∀ t k, δ ≤ ‖U t ω k‖ ∧ ‖U t ω k‖ ≤ R)
    (hPhysical : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → χ q ω ≠ 0 →
      labelsSignedZeros (p ω q.toNNReal).val (roots ω q.toNNReal) ∧
      ∀ k, U q.toNNReal ω k = roots ω q.toNNReal (label k))
    (hD : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → ∀ k,
      D.drift k q ω = χ q ω * hpFixedContourRootDrift s (p ω q.toNNReal).val (U q.toNNReal ω k))
    (hC : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → ∀ i j,
      D.covariance i j q ω = χ q ω * (if i = j then 2 * (U q.toNNReal ω i)^2 else 0)) :
    ∃ J : ι → Time → Ω → ℝ, ∃ A : ι → ι → Time → Ω → ℝ,
      (∀ k, Martingale (J k) F P) ∧
      (∀ i j, Martingale (fun t ω => J i t ω * J j t ω - A i j t ω) F P) ∧
      ∀ᵐ ω ∂P, (∀ k t, J k t ω = (U t ω k)⁻¹ - (U 0 ω k)⁻¹ -
        ∫ q in (0 : ℝ)..(t : ℝ), χ q ω *
          hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath (p ω) q.toNNReal) (label k)) ∧
      ∀ i j t, A i j t ω = ∫ q in (0 : ℝ)..(t : ℝ),
        χ q ω * (if i = j then 2 * ((U q.toNNReal ω i)⁻¹)^2 else 0) := by
  let d (k : ι) (q : ℝ) (ω : Ω) :=
    hpFixedContourRootDrift s (p ω q.toNNReal).val (U q.toNNReal ω k)
  let e (k : ι) (q : ℝ) (ω : Ω) :=
    hpJointPreExcessDrift s (huaPickrellReciprocalGraphPath (p ω) q.toNNReal) (label k)
  have hDrift : ∀ᵐ ω ∂P, ∀ q : ℝ, 0 ≤ q → χ q ω ≠ 0 → ∀ k,
      -((U q.toNNReal ω k)^2)⁻¹ * d k q ω + ((2 : ℝ≥0) : ℝ) * (U q.toNNReal ω k)⁻¹ = e k q ω := by
    filter_upwards [hPhysical] with ω hp q hq hχ k
    obtain ⟨hLabels,hU⟩ := hp q hq hχ
    dsimp only [d, e]
    rw [hU k]
    simpa only [NNReal.coe_ofNat] using
      hpFixedContourRootDrift_reciprocal_eq_preExcess s (label k) (p ω) (roots ω) q.toNNReal hLabels
  simpa only [NNReal.coe_ofNat] using
    exists_coordinateReciprocalItoTests_of_diagonalSquareRate 2 D hUa hUc hDa χ d e δ R hδ hRange
      hD (by simpa only [NNReal.coe_ofNat] using hC) hDrift

end ReciprocalWindow

end GLNSpde
