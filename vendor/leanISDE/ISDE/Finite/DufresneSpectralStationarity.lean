import ISDE.Finite.DufresneDensityTransport
import ISDE.Finite.DufresneWishartIntegrability
import ISDE.Finite.MatrixGramInvariance
import ISDE.Finite.NativeInverseLaguerreBoundary
import ISDE.EquilibriumDilation
import ISDE.Intertwiners.GeneratorStationarity

/-! Stationarity of the physical inverse-Laguerre spectral law via the
reciprocal Wishart generator of Rider–Valkó, Proposition 13. -/

open Filter Finset MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal ZeroAtInfty

namespace ISDE

open ISDE.Finite CauchyMoments OV.Orbital LaguerreGeneral.Internal

variable {N : ℕ}

private theorem integral_strictPositiveChamber_eq_zero_of_orthant
    (g : (Fin N → ℝ) → ℝ)
    (hInt : IntegrableOn g {p | ∀ i, 0 < p i})
    (hS : ∀ (σ : Equiv.Perm (Fin N)) p, g (p ∘ σ) = g p)
    (h0 : (∫ p in {p : Fin N → ℝ | ∀ i, 0 < p i}, g p) = 0) :
    (∫ p in strictPositiveFiniteChamber N, g p) = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hi : Integrable g (Measure.pi (fun _ : Fin N => μ)) := by
    simpa only [IntegrableOn, positiveOrthantVolume_eq_pi] using hInt
  have h0' : (∫ p, g p ∂Measure.pi (fun _ : Fin N => μ)) = 0 := by
    simpa only [positiveOrthantVolume_eq_pi] using h0
  have he := InterlacingDiffusions.integral_eq_factorial_mul_integral_strictChamber μ g hi hS
  rw [h0'] at he
  have hF : (N.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hAsc := (mul_eq_zero.mp he.symm).resolve_left hF
  have hPc : InterlacingDiffusions.permutedStrictChamber (Fin.revPerm : Equiv.Perm (Fin N)) =
      {p : Fin N → ℝ | StrictAnti p} := by
    ext p
    change StrictMono (p ∘ Fin.revPerm) ↔ StrictAnti p
    constructor
    · intro h i j hij
      simpa only [Function.comp_apply, Fin.revPerm_apply, Fin.rev_rev] using
        h (Fin.rev_lt_rev.mpr hij)
    · intro h i j hij
      exact h (Fin.rev_lt_rev.mpr hij)
  have hDesc := InterlacingDiffusions.integral_permutedStrictChamber_eq μ g hS
    (Fin.revPerm : Equiv.Perm (Fin N))
  rw [hPc, hAsc, ← positiveOrthantVolume_eq_pi N] at hDesc
  have hmeas : MeasurableSet {p : Fin N → ℝ | StrictAnti p} := by
    rw [← hPc]
    exact InterlacingDiffusions.measurableSet_permutedStrictChamber _
  rw [Measure.restrict_restrict hmeas] at hDesc
  exact hDesc

private theorem integral_symmetricGeneratorExtension_wishart_eq_zero
    (η : ℝ) (hη : -1 < η) {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hS : ∀ (σ : Equiv.Perm (Fin N)) p, u (p ∘ σ) = u p)
    (hK : HasCompactSupport u) :
    (∫ p in strictPositiveFiniteChamber N,
      dufresneWishartWeight η p * symmetricGeneratorExtension η u (reciprocalReverse p)) = 0 := by
  let S : Set (Fin N → ℝ) := {p | ∀ i, 0 < p i}
  let W := dufresneWishartWeight (N := N) η
  let D := symmetricGeneratorExtension η u
  let G (p : Fin N → ℝ) := W p * D (reciprocalRow p)
  have hu₂ : ContDiff ℝ 2 u := hu.of_le (by norm_num)
  obtain ⟨hD, hDS, hDK⟩ := symmetricGeneratorExtension_preserves_smooth_test η u hu hS hK
  change ∀ (σ : Equiv.Perm (Fin N)) x, D (x ∘ σ) = D x at hDS
  obtain ⟨R, hR⟩ := hDK.exists_bound_of_continuous hD.continuous
  have hW : IntegrableOn W S := integrableOn_dufresneWishartWeight η hη
  have hInt : IntegrableOn G S :=
    hW.mul_bdd (hD.continuous.measurable.comp (measurable_reciprocalRow N)).aestronglyMeasurable
      (Eventually.of_forall fun p => hR (reciprocalRow p))
  have hGS (σ : Equiv.Perm (Fin N)) (p : Fin N → ℝ) : G (p ∘ σ) = G p := by
    have hrec : reciprocalRow (p ∘ σ) = reciprocalRow p ∘ σ := rfl
    change W (p ∘ σ) * D (reciprocalRow (p ∘ σ)) = W p * D (reciprocalRow p)
    rw [hrec, hDS σ]
    change dufresneWishartWeight η (p ∘ σ) * _ = _
    simp only [W, dufresneWishartWeight, eigenvalueVandermonde_sq_comp_perm]
    congr 2
    exact Equiv.prod_comp σ (fun i => p i ^ η * Real.exp (-p i))
  have hzero : (∫ p in S, G p) = 0 := by
    have he := integral_sum_vectorPartial_dufresneWishartFlux_eq_zero hu₂ hK η
      (integrableOn_vectorPartial_dufresneWishartFlux hu₂ hK η hη)
    rw [← he]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (isOpen_positiveOrthant N).measurableSet,
      ae_injective_positiveOrthantVolume N] with p hp hDistinct
    exact (sum_vectorPartial_dufresneWishartFlux hu₂ hS η p hp hDistinct).symm
  have hc := integral_strictPositiveChamber_eq_zero_of_orthant G hInt hGS hzero
  calc
    _ = ∫ p in strictPositiveFiniteChamber N, G p := by
      apply setIntegral_congr_fun (isOpen_strictPositiveFiniteChamber N).measurableSet
      intro p _
      change W p * D (reciprocalRow p ∘ Fin.revPerm) = W p * D (reciprocalRow p)
      rw [hDS Fin.revPerm]
    _ = 0 := hc

private theorem integral_symmetricGeneratorExtension_sourceInverseLaguerreRaw_eq_zero
    (η : ℝ) (hη : -1 < η) (hN : 0 < N) {u : (Fin N → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (hS : ∀ (σ : Equiv.Perm (Fin N)) p, u (p ∘ σ) = u p)
    (hK : HasCompactSupport u) :
    (∫ x, symmetricGeneratorExtension η u x ∂sourceInverseLaguerreRaw η N) = 0 := by
  let S := strictPositiveFiniteChamber N
  let W := dufresneWishartWeight (N := N) η
  let w := fun p => ENNReal.ofReal (W p)
  let D := symmetricGeneratorExtension η u
  have hD : Continuous D := continuous_symmetricGeneratorExtension η u (hu.of_le (by norm_num))
  have hw : Measurable w := ENNReal.measurable_ofReal.comp (measurable_wishartWeight η N)
  have hwt : ∀ᵐ p ∂volume.restrict S, w p < (⊤ : ℝ≥0∞) :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [sourceInverseLaguerreRaw_eq_map_wishartWeight hN η]
  change (∫ x, D x ∂((volume.restrict S).withDensity w).map reciprocalReverse) = 0
  rw [integral_map (measurable_reciprocalReverse N).aemeasurable hD.measurable.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hw hwt]
  calc
    _ = ∫ p in S, W p * D (reciprocalReverse p) := by
      apply setIntegral_congr_fun (isOpen_strictPositiveFiniteChamber N).measurableSet
      intro p hp
      change (ENNReal.ofReal (W p)).toReal * D (reciprocalReverse p) = _
      rw [ENNReal.toReal_ofReal]
      exact mul_nonneg (prod_nonneg fun i _ => mul_nonneg (Real.rpow_nonneg (hp.2 i).le _)
        (Real.exp_pos _).le) (sq_nonneg _)
    _ = 0 := integral_symmetricGeneratorExtension_wishart_eq_zero η hη hu hS hK

private noncomputable def sourceInverseLaguerreChamberLaw
    (η : OV.Ensembles.ILParameter) (N : ℕ) : ProbabilityMeasure (WFin N) :=
  (nativeInverseLaguerrePositiveRow η N).map (dilateFiniteRow (1 / 2))

private theorem map_sourceInverseLaguerreChamberLaw (η : OV.Ensembles.ILParameter) (N : ℕ) :
    let raw := sourceInverseLaguerreRaw η.value N
    (sourceInverseLaguerreChamberLaw η N).toMeasure.map Subtype.val =
      (raw univ)⁻¹ • raw := by
  dsimp only
  have hm : Measurable (fun x : Fin N → ℝ => (1 / 2 : ℝ) • x) :=
    measurable_const_smul _
  change ((nativeInverseLaguerrePositiveRow η N).toMeasure.map
    (dilateFiniteRow (1 / 2))).map Subtype.val = _
  have he : (Subtype.val ∘ dilateFiniteRow (N := N) (1 / 2)) =
      (fun x : Fin N → ℝ => (1 / 2 : ℝ) • x) ∘ Subtype.val := by
    funext x i
    change (↑(1 / 2 : ℝ≥0) : ℝ) * x.val i = (1 / 2 : ℝ) * x.val i
    norm_num
  rw [Measure.map_map measurable_subtype_coe (continuous_dilateFiniteRow _).measurable, he,
    ← Measure.map_map hm measurable_subtype_coe, nativeInverseLaguerrePositiveRow_map_val,
    Measure.map_map hm OV.Tuple.measurable_x]
  exact nativeInverseLaguerreRow_map_half_eq_normalized_sourceInverseLaguerre η N

/-- The actual half-Gram spectral probability is the physical inverse-Laguerre
density (105), using the reciprocal Wishart flux and finite uniqueness. -/
theorem finiteMatrixHalfGramEquilibrium_eq_sourceInverseLaguerreNormalized
    {η : ℝ} {N : ℕ} (hN : 0 < N) (hη : -1 < η) :
    let raw := sourceInverseLaguerreRaw η N
    (finiteMatrixHalfGramEquilibrium η N hN hη).toMeasure.map Subtype.val =
      (raw univ)⁻¹ • raw := by
  dsimp only
  let e : OV.Ensembles.ILParameter := ⟨η, hη⟩
  let ν := sourceInverseLaguerreChamberLaw e N
  have hMap : ν.toMeasure.map Subtype.val =
      (sourceInverseLaguerreRaw η N univ)⁻¹ • sourceInverseLaguerreRaw η N :=
    map_sourceInverseLaguerreChamberLaw e N
  have hInv : IsInvariant (finiteMatrixEigenvalueSemigroup η N) ν := by
    apply isInvariant_of_generatorCore_integral_eq_zero
      (isFeller_finiteMatrixEigenvalueSemigroup η N) ν
      (finiteMatrixEigenvalueSemigroup_isGeneratorCore_symmetric η N)
    intro f g hf hg
    obtain ⟨u, hu, huS, hK, rfl⟩ := hf
    have he := hg.unique (finiteMatrixEigenvalueSemigroup_hasGeneratorValue_symmetric η hu huS hK)
    rw [he]
    let D := symmetricGeneratorExtension η u
    have hD : Continuous D := continuous_symmetricGeneratorExtension η u (hu.of_le (by norm_num))
    change (∫ x : WFin N, D x.val ∂ν.toMeasure) = 0
    rw [← integral_map measurable_subtype_coe.aemeasurable hD.measurable.aestronglyMeasurable,
      hMap, integral_smul_measure, integral_symmetricGeneratorExtension_sourceInverseLaguerreRaw_eq_zero
        η hη hN hu huS hK, smul_zero]
  rw [← finiteMatrixHalfGramEquilibrium_eq_of_isInvariant η hN hη ν hInv]
  exact hMap

end ISDE
