import ISDE.Approximation.SymmetrizedRows
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! Reconstruct a continuous density from smooth compactly supported
tests, as needed for the ordered boundary density (63) of arXiv:2408.00717v2. -/

open MeasureTheory Metric Set
open scoped BigOperators CompactlySupported ContDiff ENNReal

namespace ISDE.Approximation

section SmoothTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem measures_eq_of_smoothTests [MeasurableSpace E] [BorelSpace E]
    {μ ν : Measure E} [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (htest : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x ∂μ) = ∫ x, g x ∂ν) : μ = ν := by
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have hfcompact : IsCompact (tsupport (f : E → ℝ)) := f.hasCompactSupport
  obtain ⟨R, hR⟩ := hfcompact.isBounded.subset_closedBall (0 : E)
  let r := max R 1
  have hr : 0 < r := zero_lt_one.trans_le (le_max_right _ _)
  let φ : ContDiffBump (0 : E) := ⟨r, r+1, hr, lt_add_of_pos_right _ one_pos⟩
  let K := Metric.closedBall (0 : E) φ.rOut
  have hK : IsCompact K := isCompact_closedBall _ _
  have hφf (x : E) : φ x * f x = f x := by
    by_cases hx : x ∈ tsupport (f : E → ℝ)
    · rw [φ.one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (le_max_left R 1) (hR hx)), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hx, mul_zero]
  apply eq_of_abs_sub_lt_all
  intro ε hε
  rw [← Real.norm_eq_abs]
  let c := μ.real K + ν.real K
  have hc : 0 ≤ c := add_nonneg measureReal_nonneg measureReal_nonneg
  let δ := ε / (c+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨g, hg, hclose⟩ :=
    (f.hasCompactSupport.uniformContinuous_of_continuous f.continuous).exists_contDiff_dist_le hδ
  let g' (x : E) := φ x * g x
  have hg's : ContDiff ℝ ∞ g' := φ.contDiff.mul hg
  have hg'c : HasCompactSupport g' := φ.hasCompactSupport.mul_right
  have hfsub (x : E) : f x - g' x = φ x * (f x - g x) := by
    rw [mul_sub, hφf]
  have hbound (ρ : Measure E) [IsLocallyFiniteMeasure ρ] :
      ‖(∫ x, f x ∂ρ) - (∫ x, g' x ∂ρ)‖ ≤ δ * ρ.real K := by
    have hzero (x : E) (hx : x ∉ K) : f x - g' x = 0 := by
      rw [hfsub, φ.zero_of_le_dist (le_of_lt (lt_of_not_ge hx)), zero_mul]
    rw [← integral_sub f.integrable (hg's.continuous.integrable_of_hasCompactSupport hg'c),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
    apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
    intro x _
    rw [hfsub, norm_mul, Real.norm_of_nonneg φ.nonneg]
    have hdist : ‖f x - g x‖ < δ := by
      simpa only [dist_eq_norm, norm_sub_rev] using hclose x
    exact (mul_le_of_le_one_left (norm_nonneg _) φ.le_one).trans hdist.le
  calc
    ‖(∫ x, f x ∂μ) - (∫ x, f x ∂ν)‖
      ≤ ‖(∫ x, f x ∂μ) - (∫ x, g' x ∂μ)‖ + ‖(∫ x, f x ∂ν) - (∫ x, g' x ∂ν)‖ := by
        rw [htest g' hg's hg'c]
        rw [norm_sub_rev (∫ x, f x ∂ν)]
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ δ * c := by
      rw [show c = μ.real K + ν.real K from rfl, mul_add]
      exact add_le_add (hbound μ) (hbound ν)
    _ < ε := by
      calc
        δ * c < δ * (c+1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ
        _ = ε := div_mul_cancel₀ _ (by linarith)

private theorem nonneg_of_smoothTests [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (μ : Measure E) (p : E → ℝ) (hp : Continuous p)
    (htest : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x ∂μ) = ∫ x, p x * g x) : ∀ x, 0 ≤ p x := by
  intro x
  by_contra! hx
  have ho : IsOpen {y : E | p y < 0} := isOpen_lt hp continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho x hx
  let φ : ContDiffBump x := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let f (y : E) := -p y * φ y
  have hf : Continuous f := hp.neg.mul φ.continuous
  have hfc : HasCompactSupport f := φ.hasCompactSupport.mul_left
  have hfpos (y : E) : 0 ≤ f y := by
    by_cases hy : y ∈ Metric.ball x r
    · exact mul_nonneg (neg_nonneg.mpr (show p y < 0 from hball hy).le) φ.nonneg
    · have hφ : φ y = 0 := φ.zero_of_le_dist (le_of_not_gt hy)
      simp [f, hφ]
  have hfx : f x ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr hx.ne) (φ.pos_of_mem_ball (Metric.mem_ball_self hr)).ne'
  have hpos := hf.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) hfc hfpos hfx
  have hneg : 0 ≤ ∫ y, φ y ∂μ := integral_nonneg φ.nonneg'
  rw [htest φ φ.contDiff φ.hasCompactSupport] at hneg
  simp only [f, neg_mul, integral_neg] at hpos
  linarith

/-- A continuous function that represents a positive measure on smooth
compactly supported tests is nonnegative and gives its measure density. -/
theorem nonneg_and_eq_withDensity_of_smoothTests [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (μ : Measure E) [IsFiniteMeasure μ]
    (p : E → ℝ) (hp : Continuous p)
    (htest : ∀ g : E → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x ∂μ) = ∫ x, p x * g x) :
    (∀ x, 0 ≤ p x) ∧ μ = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by
  have hnonneg := nonneg_of_smoothTests μ p hp htest
  let ν := (volume : Measure E).withDensity (fun x => ENNReal.ofReal (p x))
  have : IsLocallyFiniteMeasure ν := IsLocallyFiniteMeasure.withDensity_ofReal hp
  refine ⟨hnonneg, measures_eq_of_smoothTests (ν := ν) fun g hg hc => ?_⟩
  rw [htest g hg hc]
  symm
  rw [show ν = volume.withDensity (fun x => ENNReal.ofReal (p x)) from rfl,
    integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnonneg _), smul_eq_mul]

end SmoothTests

open OrbitalBeta.Draft OrbitalBeta.Foundations

private theorem orderedDensity_of_symmetrized_smoothTests {K : ℕ}
    (μ : Measure (Row K)) [IsProbabilityMeasure μ]
    (p : (Fin K → ℝ) → ℝ) (hp : Continuous p)
    (hperm : ∀ (σ : Equiv.Perm (Fin K)) x, p (x ∘ σ) = p x)
    (htest : ∀ g : (Fin K → ℝ) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∫ x, g x ∂symmetrizeRowMeasure μ) = (K.factorial : ℝ)⁻¹ * ∫ x, p x * g x) :
    (∀ x, 0 ≤ p x) ∧ μ.map Subtype.val =
      (volume.restrict (descendingChamber K)).withDensity (fun x => ENNReal.ofReal (p x)) := by
  let q (x : Fin K → ℝ) := (K.factorial : ℝ)⁻¹ * p x
  have hk : 0 < (K.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos K
  have hq : Continuous q := continuous_const.mul hp
  obtain ⟨hqpos, hμ⟩ := nonneg_and_eq_withDensity_of_smoothTests (symmetrizeRowMeasure μ) q hq
    (fun g hg hs => by rw [htest g hg hs, ← integral_const_mul]; simp only [q, mul_assoc])
  let F (x : Fin K → ℝ) := ENNReal.ofReal (p x)
  have hscale : volume.withDensity (fun x => ENNReal.ofReal (q x)) =
      (K.factorial : ℝ≥0∞)⁻¹ • volume.withDensity F := by
    have he (x : Fin K → ℝ) : ENNReal.ofReal (q x) = ((K.factorial : ℝ≥0∞)⁻¹ • F) x := by
      simp only [q, F, Pi.smul_apply, smul_eq_mul, ENNReal.ofReal_mul (inv_pos.mpr hk).le,
        ENNReal.ofReal_inv_of_pos hk, ENNReal.ofReal_natCast]
    simp_rw [he]
    exact withDensity_smul _ hp.measurable.ennreal_ofReal
  let ρ := (volume.restrict (descendingChamber K)).withDensity F
  let ν : Measure (Row K) := ρ.comap (Subtype.val : Row K → Fin K → ℝ)
  have hν : ν.map Subtype.val = ρ := by
    have hcoe : MeasurableEmbedding (Subtype.val : Row K → Fin K → ℝ) :=
      MeasurableEmbedding.subtype_coe (measurableSet_descendingChamber K)
    have hrange : range (Subtype.val : Row K → Fin K → ℝ) = descendingChamber K :=
      @Subtype.range_coe (Fin K → ℝ) (descendingChamber K)
    change (ρ.comap (Subtype.val : Row K → Fin K → ℝ)).map Subtype.val = ρ
    rw [hcoe.map_comap, hrange]
    apply Measure.restrict_eq_self_of_ae_mem
    exact (ae_restrict_mem (measurableSet_descendingChamber K)).filter_mono
      (withDensity_absolutelyContinuous _ _).ae_le
  have hνsym := symmetrizeRowMeasure_eq_smul_withDensity ν F
    (fun σ x => congrArg ENNReal.ofReal (hperm σ x)) hν
  have hsym : symmetrizeRowMeasure μ = symmetrizeRowMeasure ν :=
    hμ.trans (hscale.trans hνsym.symm)
  have hsort : μ = ν := by
    rw [← map_sortedRow_symmetrizeRowMeasure μ, hsym, map_sortedRow_symmetrizeRowMeasure]
  refine ⟨fun x => nonneg_of_mul_nonneg_right (hqpos x) (inv_pos.mpr hk), ?_⟩
  rw [hsort]
  exact hν

/-- A continuous permutation-invariant density of the ordered law can be
recovered from smooth, compactly supported permutation-invariant tests. -/
theorem orderedDensity_of_symmetric_smoothTests {K : ℕ}
    (μ : Measure (Row K)) [IsProbabilityMeasure μ]
    (p : (Fin K → ℝ) → ℝ) (hp : Continuous p)
    (hperm : ∀ (σ : Equiv.Perm (Fin K)) x, p (x ∘ σ) = p x)
    (htest : ∀ g : (Fin K → ℝ) → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g →
      (∀ (σ : Equiv.Perm (Fin K)) x, g (x ∘ σ) = g x) →
      (∫ x : Row K, g x.val ∂μ) = (K.factorial : ℝ)⁻¹ * ∫ x, p x * g x) :
    (∀ x, 0 ≤ p x) ∧ μ.map Subtype.val =
      (volume.restrict (descendingChamber K)).withDensity (fun x => ENNReal.ofReal (p x)) := by
  apply orderedDensity_of_symmetrized_smoothTests μ p hp hperm
  intro g hg hs
  let c := (K.factorial : ℝ)⁻¹
  let a (x : Fin K → ℝ) := c * ∑ σ : Equiv.Perm (Fin K), g (x ∘ σ)
  have hgs (σ : Equiv.Perm (Fin K)) : ContDiff ℝ ∞ (fun x : Fin K → ℝ => g (x ∘ σ)) :=
    hg.comp (contDiff_pi.mpr fun i => contDiff_apply ℝ (fun _ : Fin K => ℝ) (σ i))
  have hgc (σ : Equiv.Perm (Fin K)) : HasCompactSupport (fun x : Fin K → ℝ => g (x ∘ σ)) := by
    let e : (Fin K → ℝ) ≃ₜ (Fin K → ℝ) := Homeomorph.piCongrLeft (Y := fun _ => ℝ) σ.symm
    have he (x : Fin K → ℝ) : e x = x ∘ σ := by
      funext i
      simpa only [e, Equiv.symm_apply_apply, Function.comp_apply] using
        Homeomorph.piCongrLeft_apply_apply (Y := fun _ : Fin K => ℝ) σ.symm x (σ i)
    convert hs.comp_homeomorph e using 1
    funext x
    exact congrArg g (he x).symm
  have ha_smooth : ContDiff ℝ ∞ a := contDiff_const.mul (ContDiff.sum fun σ _ => hgs σ)
  have ha_compact : HasCompactSupport a := by
    let b (σ : Equiv.Perm (Fin K)) (x : Fin K → ℝ) := g (x ∘ σ)
    have hb : HasCompactSupport (∑ σ : Equiv.Perm (Fin K), b σ) :=
      HasCompactSupport.finset_sum fun σ _ => hgc σ
    have he : a = (fun _ => c) * (∑ σ : Equiv.Perm (Fin K), b σ) := by
      funext x
      simp only [a, b, Pi.mul_apply, Finset.sum_apply]
    rw [he]
    exact hb.mul_left
  have ha_symm (τ : Equiv.Perm (Fin K)) (x : Fin K → ℝ) : a (x ∘ τ) = a x := by
    unfold a
    congr 1
    exact Equiv.sum_comp (Equiv.mulLeft τ) (fun σ => g (x ∘ σ))
  let G : (Fin K → ℝ) →C_c ℝ := ⟨⟨g, hg.continuous⟩, hs⟩
  have hint (σ : Equiv.Perm (Fin K)) : Integrable (fun x : Row K => g (x.val ∘ σ)) μ := by
    let f : C(Row K, (Fin K → ℝ)) :=
      ⟨fun x => x.val ∘ σ, continuous_pi fun i => (continuous_apply (σ i)).comp continuous_subtype_val⟩
    exact (G.toBoundedContinuousFunction.compContinuous f).integrable (μ := μ)
  have hleft : (∫ x : Row K, a x.val ∂μ) = ∫ x, g x ∂symmetrizeRowMeasure μ := by
    unfold a
    rw [integral_const_mul, integral_finsetSum _ (fun σ _ => hint σ)]
    have h := integral_symmetrizeRowMeasure μ.toProbabilityMeasure G.toBoundedContinuousFunction
    rw [Measure.coe_toProbabilityMeasure] at h
    exact h.symm
  have hright : (∫ x, p x * a x) = ∫ x, p x * g x := by
    have hinvariant (σ : Equiv.Perm (Fin K)) :
        (∫ x, p x * g (x ∘ σ)) = ∫ x, p x * g x := by
      simpa only [Function.comp_apply, CauchyMoments.tuplePermutation_apply, hperm] using
        (CauchyMoments.measurePreserving_tuplePermutation σ).integral_comp' (fun x => p x * g x)
    calc
      (∫ x, p x * a x) = ∫ x, c * ∑ σ : Equiv.Perm (Fin K), p x * g (x ∘ σ) := by
        congr 1
        funext x
        dsimp only [a]
        rw [mul_left_comm, Finset.mul_sum]
      _ = c * ∑ σ : Equiv.Perm (Fin K), ∫ x, p x * g (x ∘ σ) := by
        rw [integral_const_mul, integral_finsetSum _]
        exact fun σ _ => (hp.mul (hgs σ).continuous).integrable_of_hasCompactSupport (hgc σ).mul_left
      _ = ∫ x, p x * g x := by
        have hk : (K.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero K
        simp only [hinvariant, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, c, ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
  rw [← hleft, htest a ha_smooth ha_compact ha_symm, hright]

end ISDE.Approximation
