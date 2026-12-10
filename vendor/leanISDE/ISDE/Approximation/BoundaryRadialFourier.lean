import ISDE.Approximation.OrbitalHCIZ
import ISDE.Approximation.FiniteSplineLimits
import OrbitalBeta.Boundary.JointDiagonalInjectivity
import OrbitalBetaRandomEntire.PureDiagonalExport

/-! The radial Fourier pairing for the actual theta-one pure corner law.
This is the angular-coordinate test calculation in (7.12)–(7.18) of
Olshanski–Vershik, arXiv:math/9601215v1. -/

open Filter MeasureTheory ProbabilityTheory
open scoped BigOperators ContDiff SchwartzMap Topology

namespace ISDE.Approximation

open OrbitalBeta OrbitalBeta.Draft OrbitalBeta.Foundations

set_option backward.isDefEq.respectTransparency false in
/-- Mixing the finite orbital trace transform by the actual pure
boundary row law gives the product of the scalar characteristic functions. -/
theorem integral_orbitalTraceFourier_boundaryDACorner (k : ℕ)
    (w : Omega) (z : Fin (k+1) → ℝ) :
    (∫ b, orbitalTraceFourier k b z ∂boundaryDACorner k w) =
      ∏ i, charFun (finiteDiagonalLaw thetaOne w) (z i) := by
  let M := unitaryOrbitalBoundary.pure w
  have hM : Coherent (dixonAnderson (.finite thetaOne)) M :=
    (unitaryOrbitalBoundary.classification.1 w).1
  have hm : (lawRowMarginals M k : Measure (Row (k+1))) = boundaryDACorner k w :=
    (boundaryDACorner_apply k w).symm
  have hjoint : finiteOrbitalJointDiagonalLaw thetaOne k (boundaryDACorner k w) =
      Measure.pi (fun _ : Fin (k+1) => finiteDiagonalLaw thetaOne w) := by
    have hd : diagonalLaw M = iidDiagonalLaw thetaOne w :=
      OrbitalBetaRandomEntire.boundaryInterface_pure_diagonalLaw thetaOne w
    rw [← hm, finiteOrbitalJointDiagonalLaw_rowMarginal_eq thetaOne M hM, hd,
      map_initialCoordinates_iidDiagonalLaw]
  have hf : jointDiagonalFourier (Measure.pi (fun _ : Fin (k+1) => finiteDiagonalLaw thetaOne w)) z =
      ∏ i, charFun (finiteDiagonalLaw thetaOne w) (z i) := by
    simpa only [charFun_finiteDiagonalLaw] using jointDiagonalFourier_finiteDiagonalLaw_pi thetaOne w z
  rw [← hf, ← hjoint, jointDiagonalFourier_eq_integral, finiteOrbitalJointDiagonalLaw]
  let f (p : OrbitalPrefix (k+1)) := tupleAngularPhase z (prefixDiagonalVector k p)
  have hcont : Continuous f :=
    continuous_tupleAngularPhase.comp (continuous_const.prodMk (continuous_prefixDiagonalVector k))
  change _ = ∫ x, tupleAngularPhase z x ∂Measure.map (prefixDiagonalVector k)
    (orbitalBetaPrefixMeasure (.finite thetaOne) k (boundaryDACorner k w))
  rw [integral_map (measurable_prefixDiagonalVector k).aemeasurable
    (show AEStronglyMeasurable (tupleAngularPhase z) _ from
      (continuous_tupleAngularPhase.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)]
  change (∫ b, orbitalTraceFourier k b z ∂boundaryDACorner k w) =
    ∫ p, f p ∂orbitalBetaPrefixMeasure (.finite thetaOne) k (boundaryDACorner k w)
  have hI : Integrable f (orbitalBetaPrefixMeasure (.finite thetaOne) k (boundaryDACorner k w)) :=
    (integrable_const (1 : ℝ)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun p => (norm_tupleAngularPhase z _).le)
  rw [orbitalBetaPrefixMeasure, finiteOrbitalMeasure, Measure.comp_eq_comp_const_apply] at hI ⊢
  rw [Kernel.integral_comp hI]
  simp_rw [Kernel.const_apply, orbitalTraceFourier_eq_integral]
  rfl

private theorem alternating_vandermondeTest {K : ℕ} {g : (Fin K → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) (hs : HasCompactSupport g)
    (hperm : ∀ (σ : Equiv.Perm (Fin K)) x, g (x ∘ σ) = g x)
    (σ : Equiv.Perm (Fin K)) (x : Fin K → ℝ) :
    vandermondeTest hg hs (x ∘ σ) = ((Equiv.Perm.sign σ : ℤ) : ℝ) * vandermondeTest hg hs x := by
  rw [vandermondeTest_apply, vandermondeTest_apply, descendingVandermonde_comp_perm, hperm, mul_assoc]

set_option maxHeartbeats 600000 in
private theorem integral_radial_orbitalTraceFourier_of_strict (k : ℕ) (b : Row (k+1))
    (hb : StrictAnti b.val) {g : (Fin (k+1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (hperm : ∀ (σ : Equiv.Perm (Fin (k+1))) x, g (x ∘ σ) = g x) :
    (∫ z, (angularVandermonde z * angularTupleTest (vandermondeTest hg hs) z) *
      orbitalTraceFourier k b z) =
      (((k+1).factorial : ℂ) * unitaryOrbitalFactor (k+1)) * (g b.val : ℂ) := by
  have hΔ : (descendingVandermonde b.val : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ISDE.Finite.descendingVandermonde_pos hb).ne'
  apply mul_left_cancel₀ hΔ
  let θ := vandermondeTest hg hs
  calc
    _ = unitaryOrbitalFactor (k+1) *
        ∫ z, (exponentialPairingMatrix z b.val).det * angularTupleTest θ z := by
      rw [← integral_const_mul, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with z
      change (descendingVandermonde b.val : ℂ) *
        ((angularVandermonde z * angularTupleTest θ z) * orbitalTraceFourier k b z) = _
      rw [show (descendingVandermonde b.val : ℂ) *
          ((angularVandermonde z * angularTupleTest θ z) * orbitalTraceFourier k b z) =
          (angularVandermonde z * (descendingVandermonde b.val : ℂ) * orbitalTraceFourier k b z) *
            angularTupleTest θ z by ring,
        angularVandermonde_mul_orbitalTraceFourier k b hb]
      ring
    _ = _ := by
      rw [integral_exponentialPairingMatrix_mul_angularTupleTest θ
        (alternating_vandermondeTest hg hs hperm)]
      simp only [θ, vandermondeTest_apply, Complex.ofReal_mul]
      ring

private theorem integral_radial_orbitalTraceFourier (k : ℕ) (b : Row (k+1))
    {g : (Fin (k+1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (hperm : ∀ (σ : Equiv.Perm (Fin (k+1))) x, g (x ∘ σ) = g x) :
    (∫ z, (angularVandermonde z * angularTupleTest (vandermondeTest hg hs) z) *
      orbitalTraceFourier k b z) =
      (((k+1).factorial : ℂ) * unitaryOrbitalFactor (k+1)) * (g b.val : ℂ) := by
  let q (z : Fin (k+1) → ℝ) := angularVandermonde z * angularTupleTest (vandermondeTest hg hs) z
  have hq : Integrable q := integrable_angularVandermonde_mul_angularTupleTest _
  obtain ⟨a, hstrict, ha⟩ := exists_strictAnti_rowApproximation b
  have hcont (z : Fin (k+1) → ℝ) : Continuous (fun y => orbitalTraceFourier k y z) :=
    (continuous_orbitalTraceFourier k).comp (continuous_id.prodMk continuous_const)
  have hi : Tendsto (fun n => ∫ z, q z * orbitalTraceFourier k (a n) z) atTop
      (𝓝 (∫ z, q z * orbitalTraceFourier k b z)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => ‖q z‖)
      (fun n => hq.aestronglyMeasurable.mul
        ((continuous_orbitalTraceFourier k).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hq.norm (fun n => Eventually.of_forall fun z => ?_) (Eventually.of_forall fun z => ?_)
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_orbitalTraceFourier_le_one k (a n) z)
    · exact (((hcont z).tendsto b).comp ha).const_mul (q z)
  have ht : Tendsto (fun n => (((k+1).factorial : ℂ) * unitaryOrbitalFactor (k+1)) *
      (g (a n).val : ℂ)) atTop (𝓝
        ((((k+1).factorial : ℂ) * unitaryOrbitalFactor (k+1)) * (g b.val : ℂ))) := by
    have h := ((Complex.continuous_ofReal.comp (hg.continuous.comp continuous_subtype_val)).tendsto b).comp ha
    exact h.const_mul _
  exact tendsto_nhds_unique hi (ht.congr fun n =>
    (integral_radial_orbitalTraceFourier_of_strict k (a n) (hstrict n) hg hs hperm).symm)

set_option backward.isDefEq.respectTransparency false in
/-- Radial Fourier testing of a boundary row. The restriction to symmetric
tests corresponds to the invariant test in (7.11). Collisions are included
by continuity at the level of the integrated Fourier test. -/
theorem integral_boundaryDACorner_eq_weakSplineDeterminant (k : ℕ) (w : Omega)
    {g : (Fin (k+1) → ℝ) → ℝ} (hg : ContDiff ℝ ∞ g)
    (hs : HasCompactSupport g) (hperm : ∀ (σ : Equiv.Perm (Fin (k+1))) x, g (x ∘ σ) = g x) :
    (∫ y : Row (k+1), g y.val ∂boundaryDACorner k w) =
      weakSplineDeterminant (fun _ : Fin (k+1) => finiteDiagonalLaw thetaOne w)
        (vandermondeTest hg hs) := by
  apply Complex.ofReal_injective
  let θ := vandermondeTest hg hs
  let q (z : Fin (k+1) → ℝ) := angularVandermonde z * angularTupleTest θ z
  have hq : Integrable q := integrable_angularVandermonde_mul_angularTupleTest θ
  let F (p : (Fin (k+1) → ℝ) × Row (k+1)) := q p.1 * orbitalTraceFourier k p.2 p.1
  have hF : Integrable F (volume.prod (boundaryDACorner k w)) := by
    have hφ : Continuous (fun p : (Fin (k+1) → ℝ) × Row (k+1) =>
        orbitalTraceFourier k p.2 p.1) :=
      (continuous_orbitalTraceFourier k).comp (continuous_snd.prodMk continuous_fst)
    exact (hq.comp_fst _).mul_bdd hφ.aestronglyMeasurable
      (Eventually.of_forall fun p => norm_orbitalTraceFourier_le_one k p.2 p.1)
  rw [weakSplineDeterminant_const_eq_radialFourier]
  change _ = (fullDeterminantPrefactor (k+1) : ℂ) *
    ∫ z, q z * ∏ i, charFun (finiteDiagonalLaw thetaOne w) (z i)
  simp_rw [← integral_orbitalTraceFourier_boundaryDACorner k w]
  have hinside : (fun z => q z * ∫ b, orbitalTraceFourier k b z ∂boundaryDACorner k w) =
      fun z => ∫ b, q z * orbitalTraceFourier k b z ∂boundaryDACorner k w :=
    funext fun z => (integral_const_mul (q z) _).symm
  rw [hinside]
  rw [integral_integral_swap (f := fun z b => q z * orbitalTraceFourier k b z) hF]
  simp_rw [show (fun b : Row (k+1) => ∫ z, q z * orbitalTraceFourier k b z) =
      fun b => (((k+1).factorial : ℂ) * unitaryOrbitalFactor (k+1)) * (g b.val : ℂ) from
    funext fun b => integral_radial_orbitalTraceFourier k b hg hs hperm,
    integral_const_mul, ofReal_fullDeterminantPrefactor]
  have hn : (((k+1).factorial : ℂ) * unitaryOrbitalFactor (k+1)) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero (k+1)) (unitaryOrbitalFactor_ne_zero _)
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]
  exact integral_complex_ofReal.symm

end ISDE.Approximation
