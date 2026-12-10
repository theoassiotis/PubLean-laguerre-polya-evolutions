import ISDE.Finite.IndependentAffineGenerator
import ISDE.Finite.StrictDoobSemigroup
import Mathlib.Topology.ContinuousMap.CompactlySupported

/-! The paper's generator (79) for the actual conservative Doob
semigroup (78), on compact smooth tests supported in the strict chamber. -/

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal ProbabilityTheory Topology

namespace ISDE.Finite

open LaguerreGeneral.Internal ISDE.Approximation
open InterlacingDiffusions (determinantKernel)

variable {N : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

noncomputable def permuteRow (σ : Equiv.Perm (Fin N)) :
    (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) σ.symm

theorem permuteRow_apply (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :
    permuteRow σ x = x ∘ σ := by
  ext i
  change (Equiv.piCongrLeft (fun _ : Fin N => ℝ) σ.symm) x i = _
  simp [Equiv.piCongrLeft_apply]

theorem contDiff_alternatingChamberTest {g : (Fin N → ℝ) → ℝ}
    (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (alternatingChamberTest g) := by
  unfold alternatingChamberTest
  apply ContDiff.sum
  intro σ _
  have h : ContDiff ℝ ∞ (fun x : Fin N → ℝ => g (x ∘ σ)) := by
    simp_rw [← permuteRow_apply]
    exact hg.comp (permuteRow σ).contDiff
  exact contDiff_const.mul h

theorem hasCompactSupport_alternatingChamberTest {g : (Fin N → ℝ) → ℝ}
    (hg : Continuous g) (hK : HasCompactSupport g) :
    HasCompactSupport (alternatingChamberTest g) := by
  let G (σ : Equiv.Perm (Fin N)) (x : Fin N → ℝ) :=
    ((Equiv.Perm.sign σ : ℤ) : ℝ) * g (x ∘ σ)
  have hterm (σ : Equiv.Perm (Fin N)) : HasCompactSupport (G σ) := by
    have h : HasCompactSupport (fun x : Fin N → ℝ => g (x ∘ σ)) := by
      simp_rw [← permuteRow_apply]
      exact hK.comp_homeomorph (permuteRow σ).toHomeomorph
    exact h.mul_left
  classical
  let H (σ : Equiv.Perm (Fin N)) : CompactlySupportedContinuousMap (Fin N → ℝ) ℝ :=
    ⟨⟨G σ, continuous_const.mul (hg.comp
      (continuous_pi fun i => continuous_apply (σ i)))⟩, hterm σ⟩
  let K := ∑ σ : Equiv.Perm (Fin N), H σ
  have he : (K : (Fin N → ℝ) → ℝ) = alternatingChamberTest g := by
    funext x
    exact CompactlySupportedContinuousMap.sum_apply _ H x
  exact he ▸ K.hasCompactSupport

set_option maxHeartbeats 1200000 in
/-- The exact Vandermonde-weighted semigroup expectation, written as the
alternated test of the actual independent affine diffusion. -/
theorem strictDoob_expectation_eq_independent (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N) (t : ℝ≥0)
    {f : (Fin N → ℝ) → ℝ} (hf : Continuous f) (hK : HasCompactSupport f)
    (hf0 : ∀ y ∉ strictPositiveFiniteChamber N, f y = 0) :
    let g (y : Fin N → ℝ) := descendingVandermonde y * f y
    (∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel t x) =
      (Real.exp (-vandermondeEigenvalue η N * (t:ℝ)) / descendingVandermonde x.val) *
        ∫ w, alternatingChamberTest g
          (independentAffineProcess D (1-η/2-(N:ℝ)) x.val t w) ∂Measure.pi (fun _ : Fin N => P) := by
  dsimp only
  let g (y : Fin N → ℝ) := descendingVandermonde y * f y
  let b : ℝ := 1-η/2-(N:ℝ)
  let F (w : Fin N → Ω) := independentAffineProcess D b x.val t w
  let E := Real.exp (-vandermondeEigenvalue η N * (t:ℝ)) / descendingVandermonde x.val
  have hx : 0 < descendingVandermonde x.val := descendingVandermonde_pos x.property.1
  have hg : Continuous g := contDiff_descendingVandermonde.continuous.mul hf
  have hgf (y : Fin N → ℝ) (hy : y ∉ strictPositiveFiniteChamber N) : g y = 0 := by
    simp [g, hf0 y hy]
  change (∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel t x) =
    E * ∫ w, alternatingChamberTest g (F w) ∂Measure.pi (fun _ : Fin N => P)
  rcases eq_zero_or_pos t with rfl | ht
  · have he :
        (∫ w, alternatingChamberTest g (F w) ∂Measure.pi (fun _ : Fin N => P)) = g x.val := by
      rw [integral_congr_ae ((ae_independentAffineProcess_zero D b x.val).mono fun _ hw =>
        congrArg (alternatingChamberTest g) hw), integral_const, probReal_univ,
        one_smul, alternatingChamberTest_eq_on_chamber g hgf x.property]
    rw [(strictDoobSemigroup D η N).zero, Kernel.id_apply, integral_dirac' _ _,
      he]
    · simp only [E, NNReal.coe_zero, mul_zero, Real.exp_zero, g]
      field_simp
    · exact (hf.comp continuous_subtype_val).measurable.stronglyMeasurable
  let p := scalarRankTransitionDensity D η N t ht
  let w := determinantKernel p x.val
  let U := strictPositiveFiniteChamber N
  let d := finiteDoobDensity D η N t ht x.val
  have hD : Measurable d :=
    (measurable_finiteDoobDensity D η N t ht).comp (measurable_const.prodMk measurable_id)
  have hDp (y : Fin N → ℝ) (hy : y ∈ U) : 0 ≤ d y :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (div_nonneg (descendingVandermonde_pos hy.1).le hx.le))
      (scalarRankTransitionDeterminant_nonneg D η t ht _ y x.property hy)
  have hDm : ∀ᵐ y ∂volume.restrict U, 0 ≤ d y :=
    (ae_restrict_mem (isOpen_strictPositiveFiniteChamber N).measurableSet).mono hDp
  have hμ : (∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel t x) =
      ∫ y in U, d y * f y := by
    rw [← integral_map measurable_subtype_coe.aemeasurable hf.measurable.aestronglyMeasurable,
      map_strictDoobSemigroup D η t ht x, positiveChamberLebesgue_eq_strictPositive,
      integral_withDensity_eq_integral_toReal_smul hD.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    exact hDm.mono fun y hy => by
      change (ENNReal.ofReal (d y)).toReal • f y = d y * f y
      rw [ENNReal.toReal_ofReal hy, smul_eq_mul]
  let ν (i : Fin N) := scalarAffineTransitionKernel D b t (x.val i)
  have hp (i : Fin N) : Measurable (p (x.val i)) :=
    (measurable_scalarAffineTransitionDensity D b t ht).comp (measurable_const.prodMk measurable_id)
  have hIp (i : Fin N) : Integrable (p (x.val i)) :=
    integrable_scalarRankTransitionDensity D η N t ht (x.val i)
  have hpp (i : Fin N) (z : ℝ) : 0 ≤ p (x.val i) z :=
    scalarAffineTransitionDensity_nonneg D b t ht (x.val i).toNNReal z
  have hν (i : Fin N) : ν i = volume.withDensity (fun y => ENNReal.ofReal (p (x.val i) y)) := by
    have h := scalarAffineTransitionKernel_eq_withDensity D b t ht (x.val i).toNNReal
    rw [Real.coe_toNNReal _ (x.property.2 i).le] at h
    exact h
  obtain ⟨Cg, hCg⟩ := exists_nnreal_bound_of_compactSupport hg hK.mul_left
  have hAlt (y : Fin N → ℝ) : d y * f y = E * (w y * g y) := by
    simp only [d, finiteDoobDensity, E, g, w]
    ring
  have hOutside (y : Fin N → ℝ) (hy : y ∉ U) : w y * g y = 0 := by simp [hgf y hy]
  rw [hμ]
  simp_rw [hAlt]
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero hOutside]
  congr 1
  change (∫ y, (Matrix.of fun i j => p (x.val i) (y j)).det * g y) = _
  rw [← integral_alternatingChamberTest_eq_determinant (fun i => p (x.val i)) hp hIp hpp ν hν g
    hg.measurable (Cg:ℝ) hCg, ← map_independentAffineProcess_eq_pi_transition D b x.val t]
  exact integral_map (measurable_independentAffineProcess D b x.val t).aemeasurable
    (continuous_alternatingChamberTest hg).measurable.aestronglyMeasurable

theorem independentAffineGenerator_congr {f g : (Fin N → ℝ) → ℝ}
    (b : ℝ) {x : Fin N → ℝ} (h : f =ᶠ[𝓝 x] g) :
    independentAffineGenerator b f x = independentAffineGenerator b g x := by
  unfold independentAffineGenerator vectorPartial vectorSecondPartial
  rw [h.fderiv_eq, (h.fderiv).fderiv_eq]

set_option maxHeartbeats 2000000 in
/-- The exact right generator at zero of the actual Doob semigroup on smooth
compact tests that vanish off the strictly positive simple chamber. -/
theorem hasDerivWithinAt_strictDoobExpectation_zero (D : SourceBrownianBasis 1 Ω P)
    (η : ℝ) (x : strictPositiveFiniteChamber N)
    {f : (Fin N → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hK : HasCompactSupport f)
    (hf0 : ∀ y ∉ strictPositiveFiniteChamber N, f y = 0) :
    HasDerivWithinAt
      (fun t : ℝ => ∫ y, f (y : Fin N → ℝ) ∂(strictDoobSemigroup D η N).kernel t.toNNReal x)
      (unscaledInteractingGenerator η f x.val) (Ici (0:ℝ)) 0 := by
  let b : ℝ := 1-η/2-(N:ℝ)
  let m := vandermondeEigenvalue η N
  let v := descendingVandermonde x.val
  let g (y : Fin N → ℝ) := descendingVandermonde y * f y
  let a (t : ℝ) := Real.exp (-m * t) / v
  let A (t : ℝ) := ∫ w, alternatingChamberTest g (independentAffineProcess D b x.val t.toNNReal w) ∂
    Measure.pi (fun _ : Fin N => P)
  have hg : ContDiff ℝ ∞ g := contDiff_descendingVandermonde.mul hf
  have hg0 (y : Fin N → ℝ) (hy : y ∉ strictPositiveFiniteChamber N) : g y = 0 := by
    simp [g, hf0 y hy]
  have hAlt : ContDiff ℝ 2 (alternatingChamberTest g) :=
    (contDiff_alternatingChamberTest hg).of_le (by simp)
  have hAltK : HasCompactSupport (alternatingChamberTest g) :=
    hasCompactSupport_alternatingChamberTest hg.continuous hK.mul_left
  have hAEq : alternatingChamberTest g =ᶠ[𝓝 x.val] g :=
    (isOpen_strictPositiveFiniteChamber N).eventually_mem x.property |>.mono
      fun _ hy => alternatingChamberTest_eq_on_chamber g hg0 hy
  have hx : v ≠ 0 := (descendingVandermonde_pos x.property.1).ne'
  have hA0 : A 0 = v * f x.val := by
    simp only [A, Real.toNNReal_zero]
    rw [integral_congr_ae ((ae_independentAffineProcess_zero D b x.val).mono fun _ hw =>
      congrArg (alternatingChamberTest g) hw)]
    simp only [integral_const, probReal_univ, one_smul, hAEq.eq_of_nhds]
    rfl
  have ha0 : a 0 = 1/v := by simp [a]
  have ha : HasDerivAt a (-m/v) 0 := by
    have h := (((hasDerivAt_id' (0:ℝ)).const_mul (-m)).exp).div_const v
    simpa only [a, mul_zero, Real.exp_zero, one_mul, mul_one] using h
  have hL : independentAffineGenerator b (alternatingChamberTest g) x.val =
      v * (unscaledInteractingGenerator η f x.val + m * f x.val) := by
    rw [independentAffineGenerator_congr b hAEq,
      independentAffineGenerator_eq_independentGenerator η g (hg.of_le (by simp))]
    exact independentGenerator_vandermonde_mul η hf x.val x.property.1.injective
  have hA : HasDerivWithinAt A (independentAffineGenerator b (alternatingChamberTest g) x.val)
      (Ici (0:ℝ)) 0 :=
    hasDerivWithinAt_independentAffineProcess_zero D b x.val hAlt hAltK
  have hprod := ha.hasDerivWithinAt.mul hA
  rw [ha0, hA0, hL] at hprod
  have hcoeff : -m/v * (v * f x.val) + (1/v) *
      (v * (unscaledInteractingGenerator η f x.val + m * f x.val)) =
      unscaledInteractingGenerator η f x.val := by
    field_simp
    ring
  rw [hcoeff] at hprod
  apply hprod.congr
  · intro t ht
    have h := strictDoob_expectation_eq_independent D η x t.toNNReal hf.continuous hK hf0
    change _ = Real.exp (-m * (t.toNNReal : ℝ)) / v * A t at h
    rw [Real.coe_toNNReal _ (show 0 ≤ t from ht)] at h
    exact h
  · have h := strictDoob_expectation_eq_independent D η x 0 hf.continuous hK hf0
    change _ = a 0 * A 0
    simpa only [Real.toNNReal_zero, a, A, NNReal.coe_zero, b, m, v, g] using h

end ISDE.Finite
